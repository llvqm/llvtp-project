//! Tables that are too large for memory.

use std::fs::File;
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};

/// A private directory that is removed when dropped.
#[derive(Debug)]
pub struct TempDir(PathBuf);

impl TempDir {
    pub fn new() -> io::Result<Self> {
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
        loop {
            let number = NEXT.fetch_add(1, Ordering::Relaxed);
            let name = format!("llvtp-{}-{number}", std::process::id());
            let path = std::env::temp_dir().join(name);
            // Creation fails if the path exists, so nobody else's directory
            // or link is ever used.
            match builder.create(&path) {
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
                result => return result.map(|()| Self(path)),
            }
        }
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// One entry: a tag and up to four fields.
pub type Record = [u32; 5];

const PAGE_RECORDS: usize = 1024;
const PAGE_BYTES: usize = PAGE_RECORDS * size_of::<Record>();
const ABSENT: u32 = u32::MAX;

type Page = Box<[Record; PAGE_RECORDS]>;

#[derive(Debug)]
struct Frame {
    page: u32,
    /// Read since the clock hand last passed.
    recent: bool,
    changed: bool,
    records: Page,
}

/// An append-only array of records. A limited number of pages is in memory and
/// the others are in a temporary file, which is created when first needed.
#[derive(Debug)]
pub struct Spill {
    len: u32,
    max_frames: usize,
    frames: Vec<Frame>,
    /// For each page, the frame it is in, or `ABSENT`.
    places: Vec<u32>,
    hand: usize,
    file: Option<(File, TempDir)>,
    bytes: Vec<u8>,
}

impl Spill {
    /// Keeps up to `cache_bytes` in memory, but at least two pages.
    pub fn new(cache_bytes: u64) -> Self {
        let max_frames = usize::try_from(cache_bytes / PAGE_BYTES as u64).unwrap_or(usize::MAX);
        Self {
            len: 0,
            max_frames: max_frames.max(2),
            frames: Vec::new(),
            places: Vec::new(),
            hand: 0,
            file: None,
            bytes: Vec::new(),
        }
    }

    pub fn len(&self) -> u32 {
        self.len
    }

    /// Memory in use, in bytes.
    pub fn memory(&self) -> u64 {
        (self.frames.len() * PAGE_BYTES + self.places.capacity() * 4) as u64
    }

    /// Appends a record. The caller makes sure that identifiers do not run out.
    pub fn push(&mut self, record: Record) -> io::Result<()> {
        let (page, at) = split(self.len);
        let frame = if at == 0 {
            let frame = self.free_frame()?;
            self.places.push(frame as u32);
            self.frames[frame].page = page as u32;
            frame
        } else {
            self.frame_of(page)?
        };
        let frame = &mut self.frames[frame];
        frame.records[at] = record;
        frame.changed = true;
        frame.recent = true;
        self.len += 1;
        Ok(())
    }

    /// Reads a record that has been written.
    pub fn get(&mut self, id: u32) -> io::Result<Record> {
        assert!(id < self.len, "record {id} of {}", self.len);
        let (page, at) = split(id);
        let frame = self.frame_of(page)?;
        self.frames[frame].recent = true;
        Ok(self.frames[frame].records[at])
    }

    fn frame_of(&mut self, page: usize) -> io::Result<usize> {
        if self.places[page] != ABSENT {
            return Ok(self.places[page] as usize);
        }
        let frame = self.free_frame()?;
        let (file, _) = self.file.as_mut().expect("absent pages have been written");
        file.seek(SeekFrom::Start(page as u64 * PAGE_BYTES as u64))?;
        self.bytes.resize(PAGE_BYTES, 0);
        file.read_exact(&mut self.bytes)?;
        let words = self.bytes.as_chunks::<4>().0.iter().map(|&word| u32::from_le_bytes(word));
        let slots = self.frames[frame].records.as_flattened_mut();
        slots.iter_mut().zip(words).for_each(|(slot, word)| *slot = word);
        self.frames[frame].page = page as u32;
        self.places[page] = frame as u32;
        Ok(frame)
    }

    /// Returns a frame without a page, writing out an old page if necessary.
    fn free_frame(&mut self) -> io::Result<usize> {
        if self.frames.len() < self.max_frames {
            let records = Box::new([[0; 5]; PAGE_RECORDS]);
            self.frames.push(Frame { page: ABSENT, recent: false, changed: false, records });
            return Ok(self.frames.len() - 1);
        }
        let at = loop {
            let at = self.hand;
            self.hand = (at + 1) % self.frames.len();
            if !std::mem::replace(&mut self.frames[at].recent, false) {
                break at;
            }
        };
        let frame = &mut self.frames[at];
        if frame.changed {
            let file = match &mut self.file {
                Some((file, _)) => file,
                none => {
                    let dir = TempDir::new()?;
                    let mut options = File::options();
                    let options = options.read(true).write(true).create_new(true);
                    let file = options.open(dir.path().join("terms"))?;
                    &mut none.insert((file, dir)).0
                }
            };
            self.bytes.clear();
            let words = frame.records.as_flattened().iter();
            self.bytes.extend(words.flat_map(|word| word.to_le_bytes()));
            file.seek(SeekFrom::Start(u64::from(frame.page) * PAGE_BYTES as u64))?;
            file.write_all(&self.bytes)?;
            frame.changed = false;
        }
        // A page that failed to load leaves an empty frame behind.
        if frame.page != ABSENT {
            self.places[frame.page as usize] = ABSENT;
            frame.page = ABSENT;
        }
        Ok(at)
    }
}

fn split(id: u32) -> (usize, usize) {
    (id as usize / PAGE_RECORDS, id as usize % PAGE_RECORDS)
}

/// A hash table of identifiers whose entries are stored elsewhere. It takes 8
/// bytes per slot and is at most three quarters full.
#[derive(Debug, Default)]
pub struct IdTable {
    /// Hash in the upper half and identifier plus one in the lower; 0 if free.
    slots: Vec<u64>,
    len: usize,
}

impl IdTable {
    pub fn memory(&self) -> u64 {
        self.slots.capacity() as u64 * 8
    }

    /// Finds an entry with this hash for which `same` holds.
    pub fn find<E>(
        &self,
        hash: u32,
        mut same: impl FnMut(u32) -> Result<bool, E>,
    ) -> Result<Option<u32>, E> {
        if self.slots.is_empty() {
            return Ok(None);
        }
        let mask = self.slots.len() - 1;
        let mut at = hash as usize & mask;
        while self.slots[at] != 0 {
            let id = self.slots[at] as u32 - 1;
            if (self.slots[at] >> 32) as u32 == hash && same(id)? {
                return Ok(Some(id));
            }
            at = (at + 1) & mask;
        }
        Ok(None)
    }

    /// Adds an entry that is not there yet. `id` must not be `u32::MAX`.
    pub fn insert(&mut self, hash: u32, id: u32) {
        if (self.len + 1) * 4 > self.slots.len() * 3 {
            let bigger = vec![0; (self.slots.len() * 2).max(64)];
            for slot in std::mem::replace(&mut self.slots, bigger) {
                if slot != 0 {
                    self.place(slot);
                }
            }
        }
        self.place(u64::from(hash) << 32 | u64::from(id + 1));
        self.len += 1;
    }

    fn place(&mut self, slot: u64) {
        let mask = self.slots.len() - 1;
        let mut at = (slot >> 32) as usize & mask;
        while self.slots[at] != 0 {
            at = (at + 1) & mask;
        }
        self.slots[at] = slot;
    }
}

/// Strings, one after another.
#[derive(Debug, Default)]
pub struct Strings {
    text: String,
    ends: Vec<usize>,
}

impl Strings {
    pub fn push(&mut self, string: &str) -> u32 {
        self.text.push_str(string);
        self.ends.push(self.text.len());
        self.ends.len() as u32 - 1
    }

    pub fn get(&self, id: u32) -> &str {
        let id = id as usize;
        let start = if id == 0 { 0 } else { self.ends[id - 1] };
        &self.text[start..self.ends[id]]
    }

    pub fn len(&self) -> usize {
        self.ends.len()
    }

    pub fn text_len(&self) -> usize {
        self.text.len()
    }

    pub fn memory(&self) -> u64 {
        (self.text.capacity() + self.ends.capacity() * 8) as u64
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A fixed sequence that visits everything in no simple order.
    fn scattered(len: u32) -> impl Iterator<Item = u32> {
        (0..len).map(move |at| (u64::from(at) * 7919 % u64::from(len)) as u32)
    }

    #[test]
    fn spilled_records_come_back() {
        const LEN: u32 = 20_000;
        let record = |id: u32| [id, !id, id.rotate_left(7), 0, 7];
        for pages in [0, 3, 1000] {
            let mut spill = Spill::new(pages * PAGE_BYTES as u64);
            for id in 0..LEN {
                spill.push(record(id)).unwrap();
                // Reading in between moves pages, including the last one.
                let earlier = id / 3;
                assert_eq!(spill.get(earlier).unwrap(), record(earlier));
            }
            for id in scattered(LEN) {
                assert_eq!(spill.get(id).unwrap(), record(id), "{pages} pages");
            }
            assert_eq!(spill.file.is_some(), pages < 1000);
            assert!(spill.frames.len() as u64 <= pages.max(2));
            let dir = spill.file.as_ref().map(|(_, dir)| dir.path().to_owned());
            drop(spill);
            assert!(dir.is_none_or(|dir| !dir.exists()));
        }
    }

    #[test]
    fn id_tables_tell_equal_hashes_apart() {
        let mut table = IdTable::default();
        let hash = |id: u32| id % 100;
        let find = |table: &IdTable, id: u32| {
            table.find(hash(id), |other| Ok::<_, ()>(other == id)).unwrap()
        };
        for id in 0..5000 {
            assert_eq!(find(&table, id), None);
            table.insert(hash(id), id);
        }
        assert!((0..5000).all(|id| find(&table, id) == Some(id)));
        assert_eq!(table.find(1, |_| Err("failed")), Err("failed"));
    }
}
