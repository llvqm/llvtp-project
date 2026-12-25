use std::collections::BTreeSet;

use llvtp_theory::{Manifest, Role};

const MINIMAL: &str = r#"
schema = 1
theory = "t"
terms = ["bvar"]
declarations = []
conversion = []
default_axioms = []

[[revision]]
number = 1
rules = []

[[release]]
revision = 1
producer = "p"
version = "1.0"
commit = "c"
"#;

#[test]
fn built_in_manifest_is_consistent() {
    let manifest = Manifest::lean4();
    assert_eq!(manifest.theory, "lean4");
    for revision in &manifest.revisions {
        // Some release has it, and there is a checker that can be relied on.
        assert!(manifest.releases.iter().any(|release| release.revision == revision.number));
        assert!(manifest.checkers.iter().any(|checker| {
            checker.revisions.contains(&revision.number) && checker.gaps.is_empty()
        }));
        // Every pinned name is pinned exactly once in every revision, so that
        // no release can be used to get around a pin.
        let pinned = |role| -> Vec<&str> {
            manifest.pins(role, revision.number).map(|pin| pin.name.as_str()).collect()
        };
        let (primitives, axioms) = (pinned(Role::Primitive), pinned(Role::Axiom));
        assert_eq!(primitives.len(), 34);
        assert_eq!(primitives.iter().collect::<BTreeSet<_>>().len(), 34);
        let defaults: BTreeSet<&str> = manifest.default_axioms.iter().map(|a| &**a).collect();
        assert_eq!(axioms.into_iter().collect::<BTreeSet<_>>(), defaults);
    }
}

/// These entries were released with ABI 1.0. More may be added, but digests and
/// certificates depend on what a revision number means.
#[test]
fn releases_keep_their_revisions() {
    let manifest = Manifest::lean4();
    for (version, commit, number) in [
        ("4.35.0", "eb6cafb7290e8bd5f2937522d8d804f58f02bafc", 1),
        ("4.36.0", "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9", 1),
        ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36", 3),
    ] {
        assert_eq!(manifest.revision_of("lean", version, commit), Some(number));
        assert_eq!(manifest.revision_of("lean", version, "other commit"), None);
        let own = format!("{version}+{}", &commit[..12]);
        assert!(manifest.checker("leanchecker", &own, number).unwrap().gaps.is_empty());
    }
    assert!(manifest.revision(2).is_none(), "2 was used in drafts for something else");
}

#[test]
fn unclear_manifests_are_rejected() {
    assert!(Manifest::parse(MINIMAL).is_ok());
    for (broken, reason) in [
        ("[[revision]]\nnumber = 1\nrules = []", "twice"),
        ("[[revision]]\nnumber = 2", "`rules`"),
        ("[[release]]\nrevision = 1\nproducer = \"p\"\nversion = \"1.0\"\ncommit = \"d\"", "twice"),
        (
            "[[release]]\nrevision = 2\nproducer = \"p\"\nversion = \"2\"\ncommit = \"c\"",
            "not defined",
        ),
        ("[[checker]]\nid = \"c\"\nversion = \"1\"\nrevisions = [2]\ngaps = []", "not defined"),
        ("[[checker]]\nid = \"c\"\nversion = \"1\"\nrevisions = []\ngaps = []", "no revision"),
        ("[[checker]]\nid = \"c\"\nversion = \"1\"\nrevisions = [1]", "`gaps`"),
        (
            "[[checker]]\nid = \"c\"\nversion = \"1\"\nrevisions = [1]\ngaps = []\nnote = \"\"",
            "unknown key",
        ),
        ("[[checkers]]", "unknown table"),
        ("[checker]", "key = value"),
        ("commit = \"d\"", "repeated key"),
        ("a = \"\\n\"", "malformed value"),
        ("a = 01", "malformed value"),
        ("a = [1 2]", "malformed value"),
        ("a = 1 2", "unexpected text"),
        ("a = \"b", "malformed value"),
        ("A = 1", "malformed key"),
    ] {
        let error = Manifest::parse(&format!("{MINIMAL}\n{broken}\n")).unwrap_err();
        assert!(error.message.contains(reason), "{broken:?}: {error}");
    }
    let newer = MINIMAL.replace("schema = 1", "schema = 2");
    assert!(Manifest::parse(&newer).unwrap_err().message.contains("schema"));
}
