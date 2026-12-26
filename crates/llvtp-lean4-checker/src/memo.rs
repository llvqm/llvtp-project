//! Hash tables that are fast to clear, for caches that live as long as one
//! declaration or one substitution.

/// Mixes a key so that nearby ones land far apart.
#[inline]
pub(crate) fn mix(key: u64) -> u64 {
    let key = (key ^ (key >> 32)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    key ^ (key >> 29)
}

#[derive(Debug, Clone, Copy, Default)]
struct Slot {
    key: u64,
    value: u32,
    /// The slot is in use if this is the table's current round.
    round: u32,
}

/// Maps pairs of 32-bit numbers to numbers.
#[derive(Debug)]
pub(crate) struct Memo {
    slots: Vec<Slot>,
    len: usize,
    round: u32,
}

const START: usize = 1 << 8;
/// Larger tables are given back when cleared.
const KEEP: usize = 1 << 16;

impl Default for Memo {
    fn default() -> Self {
        Self { slots: vec![Slot::default(); START], len: 0, round: 1 }
    }
}

#[inline]
pub(crate) fn pair(left: u32, right: u32) -> u64 {
    u64::from(left) << 32 | u64::from(right)
}

impl Memo {
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn clear(&mut self) {
        self.len = 0;
        if self.slots.len() > KEEP || self.round == u32::MAX {
            *self = Self::default();
        } else {
            self.round += 1;
        }
    }

    /// The slot that has the key, or the free one where it belongs.
    #[inline]
    fn find(&self, key: u64) -> usize {
        let mask = self.slots.len() - 1;
        let mut at = mix(key) as usize & mask;
        loop {
            let slot = &self.slots[at];
            if slot.round != self.round || slot.key == key {
                return at;
            }
            at = (at + 1) & mask;
        }
    }

    #[inline]
    pub fn get(&self, key: u64) -> Option<u32> {
        let slot = &self.slots[self.find(key)];
        (slot.round == self.round).then_some(slot.value)
    }

    pub fn insert(&mut self, key: u64, value: u32) {
        let at = self.find(key);
        if self.slots[at].round != self.round {
            self.len += 1;
        }
        self.slots[at] = Slot { key, value, round: self.round };
        if self.len * 2 > self.slots.len() {
            let size = self.slots.len() * 2;
            let old = std::mem::replace(&mut self.slots, vec![Slot::default(); size]);
            for slot in old.into_iter().filter(|slot| slot.round == self.round) {
                let at = self.find(slot.key);
                self.slots[at] = slot;
            }
        }
    }
}
