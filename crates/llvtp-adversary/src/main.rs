//! Compares checkers on many wrong proofs.
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, HashMap};
use std::num::{NonZeroU64, NonZeroUsize};
use std::process::ExitCode;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use llvtp_adversary::judge::{Answer, Others, STACK, details, difference, llvtp, modules};
use llvtp_adversary::source::Source;
use llvtp_adversary::{KINDS, Kind, case, missing};
use llvtp_kernel::{LeanChecker, Nanoda, Toolchain};
use llvtp_theory::Manifest;

const USAGE: &str = "\
Usage: llvtp-adversary EXPORT... [OPTIONS]

Makes wrong proofs from correct exports, compares what LLVTP's checker,
leanchecker and nanoda say about them, and lists the differences.

  --kind damage|programs|universes   What to make; may be repeated (default all);
                                     only damage needs no certain constants
  --count N                          Number of cases (default 1000)
  --seed N                           Start of the random numbers (default 1)
  --revision N                       Rules to compare: 1 or 3 (default 3)
  --lean VERSION                     Release with leanchecker (default 4.36.0
                                     for revision 1 and 4.37.0 for 3)
  --nanoda VERSION                   Release with nanoda (default 4.37.0)
  --alone                            Ask only LLVTP's checker, and list what it
                                     accepts although it is certainly wrong
  --jobs N                           Cases at the same time (default 8)
  --all                              Show known differences as well
  --save DIR                         Write the files that are shown
  --case N                           Print one case and end

Exit status: 0 no unexpected difference, 1 unexpected differences or something
wrong that was accepted, 2 usage error or an export that LLVTP cannot read or that
lacks a constant, 3 no answer for more than half of the cases of a kind, so that too
little was compared.
";

/// The revisions that LLVTP's checker knows. It has no answer for others.
const REVISIONS: [u32; 2] = [1, 3];

/// A comparison that asks nobody or makes no case would find no difference, which
/// must not look like a success. So the types exclude it, and so does `parse`.
struct Args {
    exports: Vec<String>,
    kinds: Vec<Kind>,
    count: NonZeroU64,
    seed: u64,
    revision: u32,
    lean: Option<String>,
    nanoda: String,
    alone: bool,
    all: bool,
    jobs: NonZeroUsize,
    save: Option<String>,
    case: Option<u64>,
}

fn parse() -> Option<Args> {
    let mut args = Args {
        exports: vec![],
        kinds: vec![],
        count: NonZeroU64::new(1000)?,
        seed: 1,
        revision: 3,
        lean: None,
        nanoda: "4.37.0".into(),
        alone: false,
        all: false,
        jobs: NonZeroUsize::new(8)?,
        save: None,
        case: None,
    };
    let mut words = std::env::args().skip(1);
    while let Some(word) = words.next() {
        match word.as_str() {
            "--kind" => {
                let name = words.next()?;
                args.kinds.push(KINDS.iter().find(|(_, other)| *other == name)?.0);
            }
            "--count" => args.count = words.next()?.parse().ok()?,
            "--seed" => args.seed = words.next()?.parse().ok()?,
            "--revision" => args.revision = words.next()?.parse().ok()?,
            "--lean" => args.lean = Some(words.next()?),
            "--nanoda" => args.nanoda = words.next()?,
            "--alone" => args.alone = true,
            "--all" => args.all = true,
            "--jobs" => args.jobs = words.next()?.parse().ok()?,
            "--save" => args.save = Some(words.next()?),
            "--case" => args.case = Some(words.next()?.parse().ok()?),
            _ if word.starts_with('-') => return None,
            _ => args.exports.push(word),
        }
    }
    if args.kinds.is_empty() {
        args.kinds = KINDS.map(|(kind, _)| kind).to_vec();
    }
    let possible = !args.exports.is_empty() && REVISIONS.contains(&args.revision);
    possible.then_some(args)
}

/// The reason without names and numbers.
fn pattern(reason: &str) -> String {
    let reason = reason.split_once(": ").map_or(reason, |(_, reason)| reason);
    let words = reason.split(' ').map(|word| {
        let own = word.contains(|c: char| c == '.' || c == '_' || c.is_ascii_digit());
        if own || word.starts_with(char::is_uppercase) { "…" } else { word }
    });
    words.collect::<Vec<_>>().join(" ")
}

#[derive(Default)]
struct Totals {
    /// How often the checkers gave which answers, by kind.
    answers: BTreeMap<(&'static str, bool, String), usize>,
    reasons: BTreeMap<String, usize>,
    /// The cases with a difference, by whether it is unexpected, what it is and
    /// what was changed.
    differences: BTreeMap<(bool, &'static str, String), Vec<u64>>,
    unexpected: usize,
    /// By kind, the number of cases and of those that every checker decided.
    decided: BTreeMap<&'static str, [usize; 2]>,
}

impl Totals {
    /// Whether so many cases were decided that the result says something. Single
    /// cases are too much work, or cannot be read.
    fn is_enough(&self) -> bool {
        self.decided.values().all(|[cases, decided]| decided * 2 >= *cases)
    }
}

fn main() -> ExitCode {
    let Some(args) = parse() else {
        eprint!("{USAGE}");
        return ExitCode::from(2);
    };
    let manifest = Manifest::lean4();
    let mut sources = Vec::new();
    for path in &args.exports {
        let text = std::fs::read_to_string(path).map_err(|error| error.to_string());
        // If it cannot be read as it is, no case that is made from it can.
        match text.and_then(|text| modules(&manifest, &text).map(|_| Source::new(&text))) {
            Ok(source) => sources.push(source),
            Err(error) => {
                eprintln!("{path}: {error}");
                return ExitCode::from(2);
            }
        }
    }
    let names: HashMap<usize, &str> =
        KINDS.iter().map(|(kind, name)| (*kind as usize, *name)).collect();
    for (path, source) in args.exports.iter().zip(&sources) {
        if source.decls().is_empty() {
            eprintln!("{path}: it declares nothing");
            return ExitCode::from(2);
        }
        for &kind in &args.kinds {
            if let Some(constant) = missing(source, kind) {
                let name = names[&(kind as usize)];
                eprintln!(
                    "{path}: `{name}` needs the constant `{constant}`, which is not declared"
                );
                eprintln!("`--kind damage` needs none");
                return ExitCode::from(2);
            }
        }
    }
    let make = |number: u64| {
        let kind = args.kinds[number as usize % args.kinds.len()];
        let source = &sources[number as usize / args.kinds.len() % sources.len()];
        (kind, case(source, kind, args.seed, number))
    };
    if let Some(number) = args.case {
        print!("{}", make(number).1.export);
        return ExitCode::SUCCESS;
    }
    let others = (!args.alone).then(|| {
        let usual = if args.revision == 1 { "4.36.0" } else { "4.37.0" };
        let find = |version: &str| Toolchain::find(version).unwrap_or_else(|e| panic!("{e}"));
        Others {
            lean: LeanChecker::new(find(args.lean.as_deref().unwrap_or(usual))).unwrap(),
            nanoda: Nanoda::new(find(&args.nanoda)).unwrap(),
        }
    });
    let (next, totals) = (AtomicU64::new(0), Mutex::new(Totals::default()));
    let start = Instant::now();

    let work = || loop {
        let number = next.fetch_add(1, Ordering::Relaxed);
        if number >= args.count.get() {
            break;
        }
        let (kind, case) = make(number);
        let answers = match modules(&manifest, &case.export) {
            Ok(modules) => {
                let mut answers = vec![llvtp(&modules, args.revision)];
                answers.extend(others.iter().flat_map(|others| others.ask(&modules)));
                answers
            }
            Err(error) => vec![Answer::Unreadable(error); if args.alone { 1 } else { 3 }],
        };
        let letters: String = answers.iter().map(Answer::letter).collect();
        let name = names[&(kind as usize)];
        let mut totals = totals.lock().unwrap();
        let [cases, decided] = totals.decided.entry(name).or_default();
        *cases += 1;
        *decided += usize::from(answers.iter().all(Answer::is_decided));
        *totals.answers.entry((name, case.wrong, letters.clone())).or_default() += 1;
        if matches!(answers[0], Answer::Rejected(_)) {
            *totals.reasons.entry(pattern(answers[0].reason())).or_default() += 1;
        }
        let Some((note, known)) = difference(case.wrong, &answers) else { continue };
        let place = case.what.split_once(": ").map_or(&*case.what, |(_, place)| place);
        let examples = totals.differences.entry((!known, note, place.to_owned())).or_default();
        examples.push(number);
        totals.unexpected += usize::from(!known);
        if known && !args.all {
            continue;
        }
        println!("{note}: {letters} case {number}, {}", case.what);
        print!("{}", details(&answers));
        if let Some(dir) = &args.save {
            std::fs::create_dir_all(dir).unwrap();
            let path = format!("{dir}/{}-{}-{number}.ndjson", args.revision, args.seed);
            std::fs::write(path, &case.export).unwrap();
        }
    };
    std::thread::scope(|scope| {
        for _ in 0..args.jobs.get() {
            let builder = std::thread::Builder::new().stack_size(STACK);
            builder.spawn_scoped(scope, work).unwrap();
        }
    });

    let totals = totals.into_inner().unwrap();
    // If only one was asked, nothing may look as if others had agreed.
    let (asked, found) = if args.alone {
        ("llvtp alone", "wrong cases accepted")
    } else {
        ("llvtp, lean and nanoda", "unexpected differences")
    };
    println!("\nanswers of {asked} (A accepted, R rejected, - unreadable, ? none):");
    for ((kind, wrong, letters), count) in &totals.answers {
        let wrong = if *wrong { "certainly wrong" } else { "" };
        println!("{count:8} {letters:4} {kind} {wrong}");
    }
    println!("\nreasons of llvtp:");
    for (reason, count) in &totals.reasons {
        println!("{count:8} {reason}");
    }
    println!("\n{}:", if args.alone { "wrong, but accepted" } else { "differences" });
    for ((unexpected, note, place), cases) in &totals.differences {
        let mark = if *unexpected { "!" } else { " " };
        println!("{:8} {mark} {note}: {place}, such as case {}", cases.len(), cases[0]);
    }
    let seconds = start.elapsed().as_secs_f64();
    let decided: usize = totals.decided.values().map(|[_, decided]| decided).sum();
    println!(
        "\n{} cases, {decided} of them decided, {} {found}, {seconds:.0} s",
        args.count, totals.unexpected
    );
    if totals.unexpected > 0 {
        ExitCode::from(1)
    } else if !totals.is_enough() {
        eprintln!("too few cases were decided to say anything");
        ExitCode::from(3)
    } else {
        ExitCode::SUCCESS
    }
}
