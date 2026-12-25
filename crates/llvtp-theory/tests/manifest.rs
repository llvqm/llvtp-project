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
producer = "p"
version = "1.0"
commit = "c"
"#;

#[test]
fn built_in_manifest_is_consistent() {
    let manifest = Manifest::lean4();
    assert_eq!(manifest.theory, "lean4");
    for revision in &manifest.revisions {
        let (producer, version) = (&revision.producer, &revision.version);
        let found = manifest.revision_of(producer, version, &revision.commit).unwrap();
        assert_eq!(found, revision);
        assert!(manifest.revision_of(producer, version, "other commit").is_none());
        for id in ["leanchecker", "nanoda"] {
            let implements = |checker: &&llvtp_theory::Checker| {
                checker.id == id && checker.revisions.contains(&revision.number)
            };
            assert_eq!(manifest.checkers.iter().filter(implements).count(), 1, "{id}");
        }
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

#[test]
fn unclear_manifests_are_rejected() {
    assert!(Manifest::parse(MINIMAL).is_ok());
    for (broken, reason) in [
        ("[[revision]]\nnumber = 1\nproducer = \"p\"\nversion = \"2\"\ncommit = \"c\"", "twice"),
        ("[[checker]]\nid = \"c\"\nversion = \"1\"\nrevisions = [2]", "not defined"),
        ("[[checker]]\nid = \"c\"\nversion = \"1\"\nrevisions = []", "no revision"),
        ("[[checker]]\nid = \"c\"\nversion = \"1\"\nrevisions = [1]\nnote = \"\"", "unknown key"),
        ("[[revision]]\nnumber = 2", "`producer`"),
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
