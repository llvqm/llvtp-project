/*
 * LLVTP Kernel ABI, version 1.1.
 *
 * Rules that hold for every function:
 *
 *  - It returns an llvtp_status. Results go through out-parameters, which are
 *    set to NULL or zero first and are meaningful only as documented.
 *  - Its signature never changes. A different signature gets a new suffix.
 *  - Handles are opaque. A handle may be used by one thread at a time; separate
 *    handles are independent. There is no global state.
 *  - Text is UTF-8 with an explicit length and no terminator.
 *  - Option structs start with their size. A larger struct from a newer header
 *    is accepted if the fields this version does not know are zero, and in a
 *    smaller one from an older header the missing fields count as zero.
 *
 * Within major version 1, nothing declared here changes or disappears. Minor
 * versions add functions, statuses, flags and fields at the end of option
 * structs. A client works with every library of the same major version and an
 * equal or higher minor version than the header it was compiled with.
 */
#ifndef LLVTP_H
#define LLVTP_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define LLVTP_ABI_MAJOR 1
#define LLVTP_ABI_MINOR 1

/* Values are never reused. Treat unknown ones as failure. */
typedef int32_t llvtp_status;

#define LLVTP_OK 0
/* A null pointer, unknown constant, bad struct size or malformed text. */
#define LLVTP_E_ARGUMENT 1
/* The call does not fit the handle's state. */
#define LLVTP_E_STATE 2
/* The input is not well formed. */
#define LLVTP_E_FORMAT 3
/* Stored bytes do not match their digest. */
#define LLVTP_E_DIGEST 4
/* The input was written for another format or ABI version. */
#define LLVTP_E_VERSION 5
/* A resource limit was reached. */
#define LLVTP_E_LIMIT 6
/* Unknown theory or no theory revision known for the input's producer. */
#define LLVTP_E_THEORY 7
/* Reading or writing failed. */
#define LLVTP_E_IO 8
/* A checker or toolchain is not installed, or its name is unknown. */
#define LLVTP_E_UNAVAILABLE 9
/* Modules do not fit together: an import is missing or is not what the module
 * was made for, a constant is declared twice, or the theories differ. Or a term
 * has a constant that the modules do not declare, or belongs to another theory
 * revision than they do. */
#define LLVTP_E_LINK 10

/* Outcomes of a check other than acceptance. */
/* A checker found an incorrect declaration. For a question about terms, the
 * answer is no. */
#define LLVTP_E_REJECTED 16
/* The audit found a violation, such as an axiom that is not permitted, or a
 * term rests on such an axiom. */
#define LLVTP_E_REFUSED 17
/* The operation is unsupported, or no given checker implements the modules'
 * theory revision without known gaps. */
#define LLVTP_E_UNSUPPORTED 18
/* A checker is revoked for the theory revision. */
#define LLVTP_E_REVOKED 19
/* Checkers contradict each other. */
#define LLVTP_E_DISAGREEMENT 20
/* A checker timed out, crashed or gave an unclear answer. */
#define LLVTP_E_INCONCLUSIVE 21

/* A bug in LLVTP. The handles involved may only be freed. */
#define LLVTP_E_INTERNAL 255

typedef struct llvtp_env llvtp_env;
typedef struct llvtp_report llvtp_report;

/* Borrowed bytes. `ptr` may be NULL if `len` is 0. */
typedef struct llvtp_str {
    const uint8_t *ptr;
    size_t len;
} llvtp_str;

/* Bytes owned by the caller, to be freed with llvtp_buf_free_v1. */
typedef struct llvtp_buf {
    uint8_t *ptr;
    size_t len;
} llvtp_buf;

/* Containers are bidirectional for all theories. A Lean export is also
 * bidirectional. Rocq and Agda read their NDJSON exports on import and write
 * source on export. Using a format in the wrong direction or with another
 * theory gives LLVTP_E_ARGUMENT. */
#define LLVTP_FORMAT_CONTAINER 1u
#define LLVTP_FORMAT_LEAN4_EXPORT 2u
#define LLVTP_FORMAT_ROCQ_EXPORT 3u
#define LLVTP_FORMAT_ROCQ_SOURCE 4u
#define LLVTP_FORMAT_AGDA_EXPORT 5u
#define LLVTP_FORMAT_AGDA_SOURCE 6u

/* Added in 1.1. Strings are copied during creation. */
typedef struct llvtp_theory_options_v1 {
    uint32_t struct_size;
    uint32_t reserved; /* must be 0 */
    llvtp_str theory; /* "lean4", "rocq" or "agda" */
    /* Directory built by scripts/rocq_exporter.sh. Required to check Rocq
     * proofs, optional for other Rocq operations, empty for other theories.
     * Relative to the working directory at creation. No environment variable
     * is consulted for this path. Use only a trusted installation. */
    llvtp_str rocq_exporter;
} llvtp_theory_options_v1;

typedef struct llvtp_env_options_v1 {
    uint32_t struct_size;
    uint32_t reserved; /* must be 0 */
    uint64_t max_container_bytes; /* for each module; 0 for the default */
    uint64_t max_terms; /* in each module; 0 for the default */
    /* Approximate memory for tables in bytes; 0 for the default of
     * 1 GiB. Buffers of the client and checkers are not included. */
    uint64_t max_memory;
} llvtp_env_options_v1;

/* An axiom that a check may rest on. An empty digest means the theory's own
 * pin, if there is one. Digests are written "sha256:" and 64 hex digits. */
typedef struct llvtp_axiom_v1 {
    llvtp_str name;
    llvtp_str digest;
} llvtp_axiom_v1;

/* Permit only the axioms that are listed. */
#define LLVTP_CHECK_NO_DEFAULT_AXIOMS 1u
/* Accept even if every checker follows another revision of the theory than the
 * modules or has known gaps. */
#define LLVTP_CHECK_ALLOW_OTHER_REVISION 2u

typedef struct llvtp_check_options_v1 {
    uint32_t struct_size;
    uint32_t flags;
    /* All listed checkers must accept. Lean supports "leanchecker" (default),
     * "llvtp" and "nanoda". Rocq and Agda use "rocq" and "agda" respectively,
     * also when the list is empty. */
    const llvtp_str *backends;
    size_t backend_count;
    /* Version or directory of the Lean toolchain that provides leanchecker and
     * nanoda. If empty, the version that produced the first module. The checker
     * llvtp is part of the library and needs no toolchain.
     * Rocq and Agda require a trusted installation directory with bin/rocq
     * or bin/agda, relative to the working directory at check time or absolute.
     * The input file cannot select an installation. */
    llvtp_str toolchain;
    /* Axioms permitted in addition to the theory's defaults. */
    const llvtp_axiom_v1 *axioms;
    size_t axiom_count;
    /* Constants that must be present. */
    const llvtp_str *required;
    size_t required_count;
    uint64_t timeout_ms; /* for each checker; 0 for the default */
} llvtp_check_options_v1;

typedef struct llvtp_term_options_v1 {
    uint32_t struct_size;
    uint32_t flags; /* must be 0 */
    uint64_t timeout_ms; /* 0 for the default */
} llvtp_term_options_v1;

/* Checker capabilities. */
#define LLVTP_CAP_REPORTS_COUNT 1u
#define LLVTP_CAP_ENFORCES_AXIOMS 2u
#define LLVTP_CAP_EXPLAINS_REJECTION 4u

/* Version of the loaded library. Its major version must be LLVTP_ABI_MAJOR and
 * its minor version at least LLVTP_ABI_MINOR. */
llvtp_status llvtp_abi_version_v1(uint32_t *major, uint32_t *minor);

/* Name of a status, valid forever. LLVTP_E_ARGUMENT for unknown values. */
llvtp_status llvtp_status_string_v1(llvtp_status status, llvtp_str *out);

/* Capabilities of a Lean checker, as a set of LLVTP_CAP_* bits. */
llvtp_status llvtp_backend_caps_v1(llvtp_str backend, uint64_t *out);

/* Added in 1.1. Returns LLVTP_E_THEORY for an unknown theory and
 * LLVTP_E_UNAVAILABLE for a checker outside its set. No program is run. */
llvtp_status llvtp_theory_backend_caps_v1(llvtp_str theory, llvtp_str backend, uint64_t *out);

/* Creates an environment for the Lean 4 theory. `options` may be NULL. */
llvtp_status llvtp_env_create_v1(const llvtp_env_options_v1 *options, llvtp_env **out);

/* Added in 1.1. `theory` is required. `options` may be NULL. The environment
 * accepts containers only of the chosen theory (LLVTP_E_LINK) with known
 * revisions (LLVTP_E_VERSION). An unknown theory gives LLVTP_E_THEORY. */
llvtp_status llvtp_env_create_for_theory_v1(const llvtp_theory_options_v1 *theory,
                                           const llvtp_env_options_v1 *options, llvtp_env **out);

/* Frees an environment. NULL is allowed. */
llvtp_status llvtp_env_free_v1(llvtp_env *env);

/* Reads modules and links them to those already in the environment, which must
 * have everything the new ones import. Several containers may follow each other
 * in `data`. Declarations of a Lean export that are already there are compared
 * and not added again. After a failed import the environment is as before.
 * Importing does not check proofs. */
llvtp_status llvtp_env_import_v1(llvtp_env *env, uint32_t format, const uint8_t *data, size_t len);

/* Like llvtp_env_import_v1, but reads a file, a part at a time. */
llvtp_status llvtp_env_import_file_v1(llvtp_env *env, uint32_t format, llvtp_str path);

/* Messages about the last call that failed on this environment. They are valid
 * until the next call on it. */
llvtp_status llvtp_env_diag_count_v1(const llvtp_env *env, size_t *out);
llvtp_status llvtp_env_diag_get_v1(const llvtp_env *env, size_t index, llvtp_str *out);

/* Writes all modules as consecutive containers, one Lean export, one Rocq
 * source file or one Agda source file. An empty environment gives LLVTP_E_STATE.
 * Source output requires a single supported library. */
llvtp_status llvtp_export_v1(llvtp_env *env, uint32_t format, llvtp_buf *out);

/* Like llvtp_export_v1, but writes a file, a part at a time. An existing file
 * is replaced, and only when the new one is complete. */
llvtp_status llvtp_export_file_v1(llvtp_env *env, uint32_t format, llvtp_str path);

/*
 * Checks all modules of an environment together. `options` may be NULL.
 *
 * Returns LLVTP_OK only if everything was accepted. For the outcomes
 * LLVTP_E_REJECTED to LLVTP_E_INCONCLUSIVE, `*out` is a report that says why;
 * for other errors it is NULL and the environment has the messages. This call
 * can take long, and starts external programs unless llvtp is the only checker.
 */
llvtp_status llvtp_check_v1(llvtp_env *env, const llvtp_check_options_v1 *options,
                            llvtp_report **out);

/* Added in 1.1. Compares the loaded declarations and audit to a trusted
 * certificate. No proofs are rechecked and the certificate is unsigned.
 * LLVTP_E_FORMAT for malformed text, LLVTP_E_STATE for a mismatch or empty
 * environment, LLVTP_E_UNSUPPORTED for an unknown or insufficient checker,
 * LLVTP_E_REVOKED for a revocation, LLVTP_E_REFUSED for an audit failure.
 * Diagnostics are kept in the environment. */
llvtp_status llvtp_certificate_validate_v1(llvtp_env *env, llvtp_str certificate);

/*
 * Questions about single terms may use the constants of a Lean environment.
 * Rocq and Agda return LLVTP_E_UNSUPPORTED.
 *
 * The modules themselves are taken for granted. `report` therefore has to come
 * from a check that accepted exactly the declarations that the environment has
 * now, by whatever checkers; otherwise the result is LLVTP_E_STATE. A term must
 * not rest on axioms other than those that this check permitted, or the result
 * is LLVTP_E_REFUSED. `options` may be NULL.
 *
 * With LLVTP_FORMAT_LEAN4_EXPORT, a term is written like an export without
 * declarations: the metadata, then names, levels and terms, of which the last
 * one is meant. Its constants must be declared by the modules, and it must
 * belong to the same revision of the theory, or the result is LLVTP_E_LINK.
 * Variables must be bound within the term. Universe parameters are not
 * declared; the same name means the same parameter in both terms. The format
 * LLVTP_FORMAT_CONTAINER has no single terms and gives LLVTP_E_ARGUMENT.
 *
 * Each function returns LLVTP_OK only if the answer is yes, LLVTP_E_REJECTED if
 * it is no, and LLVTP_E_INCONCLUSIVE if there is none. The environment has the
 * messages. The checker llvtp gives the answers; if it does not implement the
 * theory revision or is revoked for it, the result is LLVTP_E_UNSUPPORTED or
 * LLVTP_E_REVOKED. The first question about an environment takes longer,
 * because all modules have to be read.
 */

/* Checks a term and writes its type to `out`, in the same format. The type is
 * correct, but otherwise unspecified: any type that is equal by definition can
 * be returned, and names of bound variables are not kept. */
llvtp_status llvtp_check_type_v1(llvtp_env *env, const llvtp_report *report,
                                 const llvtp_term_options_v1 *options, uint32_t format,
                                 llvtp_str term, llvtp_buf *out);

/* Checks that `statement` is a proposition and that `proof` proves it. */
llvtp_status llvtp_check_proof_v1(llvtp_env *env, const llvtp_report *report,
                                  const llvtp_term_options_v1 *options, uint32_t format,
                                  llvtp_str statement, llvtp_str proof);

/* Checks that two terms have the same type and are equal by definition. */
llvtp_status llvtp_check_defeq_v1(llvtp_env *env, const llvtp_report *report,
                                  const llvtp_term_options_v1 *options, uint32_t format,
                                  llvtp_str left, llvtp_str right);

/* The status that llvtp_check_v1 returned with the report. */
llvtp_status llvtp_report_outcome_v1(const llvtp_report *report, llvtp_status *out);

/* SHA-256 digest of all declarations that were checked, in order. It does not
 * depend on how they are divided into modules. */
llvtp_status llvtp_report_module_v1(const llvtp_report *report, uint8_t out[32]);

/* Reasons for not accepting the modules, valid as long as the report. */
llvtp_status llvtp_report_diag_count_v1(const llvtp_report *report, size_t *out);
llvtp_status llvtp_report_diag_get_v1(const llvtp_report *report, size_t index, llvtp_str *out);

/* The certificate, valid as long as the report. LLVTP_E_STATE if they
 * were not accepted. */
llvtp_status llvtp_report_certificate_v1(const llvtp_report *report, llvtp_str *out);

/* Frees a report. NULL is allowed. */
llvtp_status llvtp_report_free_v1(llvtp_report *report);

/* Frees a buffer and sets it to empty. NULL and empty buffers are allowed. */
llvtp_status llvtp_buf_free_v1(llvtp_buf *buf);

#ifdef __cplusplus
}
#endif

#endif /* LLVTP_H */
