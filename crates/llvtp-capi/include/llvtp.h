/*
 * LLVTP Kernel ABI, draft 0.1.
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
 *    is accepted if the fields this version does not know are zero.
 *
 * While the major version is 0, any of this may still change.
 */
#ifndef LLVTP_H
#define LLVTP_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define LLVTP_ABI_MAJOR 0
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
/* No theory revision is known for the input's producer. */
#define LLVTP_E_THEORY 7
/* Reading or writing failed. */
#define LLVTP_E_IO 8
/* A checker or toolchain is not installed, or its name is unknown. */
#define LLVTP_E_UNAVAILABLE 9

/* Outcomes of a check other than acceptance. */
/* A checker found an incorrect declaration. */
#define LLVTP_E_REJECTED 16
/* The audit found a violation, such as an axiom that is not permitted. */
#define LLVTP_E_REFUSED 17
/* No given checker implements the module's theory revision. */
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

/* Module formats. */
#define LLVTP_FORMAT_CONTAINER 1u
#define LLVTP_FORMAT_LEAN4_EXPORT 2u

typedef struct llvtp_env_options_v1 {
    uint32_t struct_size;
    uint32_t reserved; /* must be 0 */
    uint64_t max_container_bytes; /* 0 for the default */
    uint64_t max_terms; /* 0 for the default */
} llvtp_env_options_v1;

/* An axiom that a check may rest on. An empty digest means the theory's own
 * pin, if there is one. Digests are written "sha256:" and 64 hex digits. */
typedef struct llvtp_axiom_v1 {
    llvtp_str name;
    llvtp_str digest;
} llvtp_axiom_v1;

/* Permit only the axioms that are listed. */
#define LLVTP_CHECK_NO_DEFAULT_AXIOMS 1u
/* Accept checkers that implement another revision of the theory. */
#define LLVTP_CHECK_ALLOW_OTHER_REVISION 2u

typedef struct llvtp_check_options_v1 {
    uint32_t struct_size;
    uint32_t flags;
    /* Checkers to run: "leanchecker", "nanoda". All must accept. If there are
     * none, leanchecker is used. */
    const llvtp_str *backends;
    size_t backend_count;
    /* Version or directory of the Lean toolchain that provides the checkers.
     * If empty, the version that produced the module. */
    llvtp_str toolchain;
    /* Axioms permitted in addition to the theory's defaults. */
    const llvtp_axiom_v1 *axioms;
    size_t axiom_count;
    /* Constants that must be present. */
    const llvtp_str *required;
    size_t required_count;
    uint64_t timeout_ms; /* for each checker; 0 for the default */
} llvtp_check_options_v1;

/* Checker capabilities. */
#define LLVTP_CAP_REPORTS_COUNT 1u
#define LLVTP_CAP_ENFORCES_AXIOMS 2u
#define LLVTP_CAP_EXPLAINS_REJECTION 4u

/* Version of the loaded library, to be compared with LLVTP_ABI_MAJOR and
 * LLVTP_ABI_MINOR. While the major version is 0, both must be equal. */
llvtp_status llvtp_abi_version_v1(uint32_t *major, uint32_t *minor);

/* Name of a status, valid forever. LLVTP_E_ARGUMENT for unknown values. */
llvtp_status llvtp_status_string_v1(llvtp_status status, llvtp_str *out);

/* Capabilities of a checker, as a set of LLVTP_CAP_* bits. */
llvtp_status llvtp_backend_caps_v1(llvtp_str backend, uint64_t *out);

/* Creates an environment for the Lean 4 theory. `options` may be NULL. */
llvtp_status llvtp_env_create_v1(const llvtp_env_options_v1 *options, llvtp_env **out);

/* Frees an environment. NULL is allowed. */
llvtp_status llvtp_env_free_v1(llvtp_env *env);

/* Reads a module. An environment holds at most one; a second import fails with
 * LLVTP_E_STATE. After a failed import the environment is still empty.
 * Importing does not check proofs. */
llvtp_status llvtp_env_import_v1(llvtp_env *env, uint32_t format, const uint8_t *data, size_t len);

/* Messages about the last call that failed on this environment. They are valid
 * until the next call on it. */
llvtp_status llvtp_env_diag_count_v1(const llvtp_env *env, size_t *out);
llvtp_status llvtp_env_diag_get_v1(const llvtp_env *env, size_t index, llvtp_str *out);

/* Writes the module of an environment. */
llvtp_status llvtp_export_v1(llvtp_env *env, uint32_t format, llvtp_buf *out);

/*
 * Checks the module of an environment. `options` may be NULL.
 *
 * Returns LLVTP_OK only if the module was accepted. For the outcomes
 * LLVTP_E_REJECTED to LLVTP_E_INCONCLUSIVE, `*out` is a report that says why;
 * for other errors it is NULL and the environment has the messages. This call
 * starts external programs and can take long.
 */
llvtp_status llvtp_check_v1(llvtp_env *env, const llvtp_check_options_v1 *options,
                            llvtp_report **out);

/* The status that llvtp_check_v1 returned with the report. */
llvtp_status llvtp_report_outcome_v1(const llvtp_report *report, llvtp_status *out);

/* SHA-256 digest of the module that was checked. */
llvtp_status llvtp_report_module_v1(const llvtp_report *report, uint8_t out[32]);

/* Reasons for not accepting the module, valid as long as the report. */
llvtp_status llvtp_report_diag_count_v1(const llvtp_report *report, size_t *out);
llvtp_status llvtp_report_diag_get_v1(const llvtp_report *report, size_t index, llvtp_str *out);

/* The certificate, valid as long as the report. LLVTP_E_STATE if the module
 * was not accepted. */
llvtp_status llvtp_report_certificate_v1(const llvtp_report *report, llvtp_str *out);

/* Frees a report. NULL is allowed. */
llvtp_status llvtp_report_free_v1(llvtp_report *report);

/* Frees a buffer and sets it to empty. NULL and empty buffers are allowed. */
llvtp_status llvtp_buf_free_v1(llvtp_buf *buf);

#ifdef __cplusplus
}
#endif

#endif /* LLVTP_H */
