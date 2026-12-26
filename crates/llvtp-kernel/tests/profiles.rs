//! Compatibility across releases. These tests need no installed prover.
use std::fmt::Write;
use std::fs;
use std::path::Path;

use llvtp_ir::{Limits, ModuleDigests, decode};
use llvtp_kernel::{CertError, Certificate, Environment, LoadOptions};
use llvtp_theory::{Manifest, Revocation, Role};

fn tests() -> &'static Path {
    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests"))
}

#[test]
fn revision_one_uses_the_published_names_and_releases() {
    for (theory, version, build) in [("rocq", "9.3.1", "vo-90301"), ("agda", "2.9.0", "v2.9.0")] {
        assert!(Manifest::builtin(&format!("{theory}-draft")).is_none());
        let manifest = Manifest::builtin(theory).unwrap();
        assert_eq!(manifest.theory, theory);
        assert_eq!(manifest.revision_of(theory, version, build), Some(1));
        assert_eq!(manifest.revision_of(theory, version, "another build"), None);
        assert!(manifest.checker(theory, version, 1).unwrap().gaps.is_empty());
        assert_eq!(manifest.pins(Role::Primitive, 1).count(), 2);
        assert_eq!(manifest.permitted_by_default().count(), 0);
    }
    assert_eq!(Manifest::rocq().revision_of("rocq", "9.3.0", "vo-90300"), None);
    assert!(Manifest::rocq().checker("rocq", "9.3.0", 1).is_none());
}

// The module digest covers the exact closures. Pin the semantic digests
// separately as well, since they determine the result of re-export checks.
fn declaration_digests(bytes: &[u8]) -> String {
    let limits = Limits::default();
    let module = decode(bytes, &limits).unwrap().module;
    let digests = ModuleDigests::compute(&module, &limits).unwrap();
    let mut text = String::new();
    for id in module.decl_ids() {
        let name = module.display_name(module.decl(id).name());
        let d = digests.decl(id);
        writeln!(text, "{name} {} {} {} {}", d.exact, d.semantic, d.closure, d.semantic_closure)
            .unwrap();
    }
    text
}

#[test]
fn reference_exports_containers_digests_and_certificates_agree() {
    for theory in ["rocq", "agda"] {
        for name in ["transport", "natural", "lists"] {
            let stem = tests().join(format!("abi/1.1/{theory}-{name}"));
            let export =
                fs::read(tests().join(format!("fixtures/{theory}/{name}.ndjson"))).unwrap();
            let bytes = fs::read(stem.with_extension("llvtp")).unwrap();
            let digest = fs::read_to_string(stem.with_extension("digest")).unwrap();
            let decls = fs::read_to_string(stem.with_extension("decls")).unwrap();
            assert_eq!(declaration_digests(&bytes), decls, "{theory} {name}");
            let text = fs::read_to_string(stem.with_extension("cert")).unwrap();
            let cert: Certificate = text.parse().unwrap();
            assert_eq!(cert.to_string(), text);
            assert_eq!((cert.theory.as_str(), cert.revision), (theory, 1));
            assert_eq!(format!("{}\n", cert.module), digest);
            let manifest = Manifest::builtin(theory).unwrap();
            let mut from_export = Environment::new(manifest.clone(), LoadOptions::default());
            from_export.load_prover_export(export.as_slice()).unwrap();
            let mut from_disk = Environment::new(manifest, LoadOptions::default());
            from_disk.load_containers_for_theory(bytes.as_slice()).unwrap();
            for env in [&from_export, &from_disk] {
                let mut stored = Vec::new();
                env.write_containers(&mut stored).unwrap();
                assert_eq!(stored, bytes, "{theory} {name}");
                assert_eq!(env.library().digest(0), cert.module);
                env.validate(&cert).unwrap().unwrap();
                let mut wrong = cert.clone();
                wrong.revision += 1;
                assert_eq!(
                    env.validate(&wrong).unwrap(),
                    Err(CertError::Mismatch { what: "theory" })
                );
                let mut old = cert.clone();
                old.theory.push_str("-draft");
                assert_eq!(
                    env.validate(&old).unwrap(),
                    Err(CertError::Mismatch { what: "theory" })
                );
                let mut unknown = cert.clone();
                unknown.checkers[0].version = "unknown".into();
                assert!(matches!(
                    env.validate(&unknown).unwrap(),
                    Err(CertError::UnknownChecker { .. })
                ));
            }
        }
    }
}

#[test]
fn certificates_remain_subject_to_pins_and_revocation() {
    for theory in ["rocq", "agda"] {
        let stem = tests().join(format!("abi/1.1/{theory}-transport"));
        let bytes = fs::read(stem.with_extension("llvtp")).unwrap();
        let cert: Certificate =
            fs::read_to_string(stem.with_extension("cert")).unwrap().parse().unwrap();
        let validate = |manifest| {
            let mut env = Environment::new(manifest, LoadOptions::default());
            env.load_containers_for_theory(bytes.as_slice()).unwrap();
            env.validate(&cert).unwrap()
        };
        let mut modified = Manifest::builtin(theory).unwrap();
        modified.pins[0].digest = cert.module;
        assert!(matches!(validate(modified), Err(CertError::Audit(_))));
        let mut revoked = Manifest::builtin(theory).unwrap();
        revoked.revoked.push(Revocation {
            revision: 1,
            checker: theory.to_owned(),
            version: cert.checkers[0].version.clone(),
            reason: "test".into(),
        });
        assert!(matches!(validate(revoked), Err(CertError::Revoked { .. })));
    }
}

#[test]
fn a_foreign_container_does_not_change_the_environment() {
    let rocq = include_bytes!("../../../tests/abi/1.1/rocq-lists.llvtp");
    let agda = include_bytes!("../../../tests/abi/1.1/agda-lists.llvtp");
    let mut env = Environment::new(Manifest::rocq(), LoadOptions::default());
    assert!(env.load_containers_for_theory(&agda[..]).is_err());
    assert!(env.library().is_empty());
    assert!(env.load_containers_for_theory(&[&rocq[..], &agda[..]].concat()[..]).is_err());
    assert!(env.library().is_empty());
    env.load_containers_for_theory(&rocq[..]).unwrap();
    let mut bytes = Vec::new();
    env.write_containers(&mut bytes).unwrap();
    assert_eq!(bytes, rocq[..]);
}

#[test]
fn an_unknown_revision_is_refused_when_the_theory_was_chosen() {
    use llvtp_ir::{IrError, Library, ModuleBuilder, encode_within};
    use llvtp_kernel::{EnvError, LoadError};
    for theory in ["lean4", "rocq", "agda"] {
        let manifest = Manifest::builtin(theory).unwrap();
        let release = &manifest.releases[0];
        let limits = Limits::default();
        let meta = llvtp_ir::Meta {
            theory: theory.into(),
            theory_revision: 99,
            producer_name: release.producer.clone(),
            producer_version: release.version.clone(),
            producer_commit: release.commit.clone(),
            source_format: String::new(),
            source_version: String::new(),
        };
        let module = ModuleBuilder::new(limits.clone()).finish(meta);
        let bytes = encode_within(&module, &Library::new(), &limits).unwrap();
        let mut env = Environment::new(manifest, LoadOptions::default());
        let error = env.load_containers_for_theory(bytes.as_slice()).unwrap_err();
        assert!(
            matches!(error, EnvError::Load(LoadError::Ir(IrError::UnsupportedVersion { .. }))),
            "{error}"
        );
        env.load_containers(bytes.as_slice()).unwrap();
    }
}
