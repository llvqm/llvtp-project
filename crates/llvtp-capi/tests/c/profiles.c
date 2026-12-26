/* A client of ABI 1.1. The reference files cover both delegated theories. */
#include "client.h"

_Static_assert(LLVTP_ABI_MAJOR == 1 && LLVTP_ABI_MINOR >= 1, "needs ABI 1.1");
_Static_assert(LLVTP_FORMAT_CONTAINER == 1 && LLVTP_FORMAT_LEAN4_EXPORT == 2,
               "formats in ABI 1.0");
_Static_assert(LLVTP_FORMAT_ROCQ_EXPORT == 3 && LLVTP_FORMAT_ROCQ_SOURCE == 4 &&
               LLVTP_FORMAT_AGDA_EXPORT == 5 && LLVTP_FORMAT_AGDA_SOURCE == 6,
               "formats added in ABI 1.1");
_Static_assert(offsetof(llvtp_theory_options_v1, theory) == 8, "theory");
_Static_assert(offsetof(llvtp_theory_options_v1, rocq_exporter) == 8 + sizeof(llvtp_str),
               "rocq_exporter");
_Static_assert(sizeof(llvtp_theory_options_v1) == 8 + 2 * sizeof(llvtp_str), "theory options");

static llvtp_str bytes(llvtp_buf value) {
    llvtp_str result = {value.ptr, value.len};
    return result;
}

static void same(llvtp_str a, llvtp_str b) {
    CHECK(a.len == b.len && memcmp(a.ptr, b.ptr, a.len) == 0);
}

static void diagnostic(llvtp_env *env, const char *part) {
    size_t count;
    llvtp_str message;
    CHECK(llvtp_env_diag_count_v1(env, &count) == LLVTP_OK && count > 0);
    CHECK(llvtp_env_diag_get_v1(env, 0, &message) == LLVTP_OK && contains(message, part));
}

static void arguments(llvtp_str theory) {
    llvtp_env *env = NULL;
    llvtp_theory_options_v1 profile = {.struct_size = sizeof(profile), .theory = theory};
    CHECK(llvtp_env_create_for_theory_v1(NULL, NULL, &env) == LLVTP_E_ARGUMENT && !env);
    CHECK(llvtp_env_create_for_theory_v1(&profile, NULL, NULL) == LLVTP_E_ARGUMENT);
    profile.struct_size--;
    CHECK(llvtp_env_create_for_theory_v1(&profile, NULL, &env) == LLVTP_E_ARGUMENT && !env);
    profile.struct_size++;
    profile.reserved = 1;
    CHECK(llvtp_env_create_for_theory_v1(&profile, NULL, &env) == LLVTP_E_ARGUMENT && !env);
    profile.reserved = 0;
    profile.theory = str("rocq-draft");
    CHECK(llvtp_env_create_for_theory_v1(&profile, NULL, &env) == LLVTP_E_THEORY && !env);
    profile.theory = str("agda-draft");
    CHECK(llvtp_env_create_for_theory_v1(&profile, NULL, &env) == LLVTP_E_THEORY && !env);
    profile.theory = str("lean4");
    profile.rocq_exporter = str("other");
    CHECK(llvtp_env_create_for_theory_v1(&profile, NULL, &env) == LLVTP_E_ARGUMENT && !env);
    profile.rocq_exporter = str("");
    CHECK(llvtp_env_create_for_theory_v1(&profile, NULL, &env) == LLVTP_OK && env);
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);
    struct {
        llvtp_theory_options_v1 v1;
        uint64_t future;
    } extended = {.v1 = profile};
    extended.v1.struct_size = sizeof(extended);
    CHECK(llvtp_env_create_for_theory_v1(&extended.v1, NULL, &env) == LLVTP_OK && env);
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);
    extended.future = 1;
    CHECK(llvtp_env_create_for_theory_v1(&extended.v1, NULL, &env) == LLVTP_E_ARGUMENT && !env);

    uint64_t caps, old;
    CHECK(llvtp_backend_caps_v1(theory, &caps) == LLVTP_E_UNAVAILABLE && !caps);
    CHECK(llvtp_theory_backend_caps_v1(theory, theory, &caps) == LLVTP_OK);
    CHECK(caps == (LLVTP_CAP_REPORTS_COUNT | LLVTP_CAP_ENFORCES_AXIOMS |
                   LLVTP_CAP_EXPLAINS_REJECTION));
    CHECK(llvtp_theory_backend_caps_v1(theory, str("llvtp"), &caps) == LLVTP_E_UNAVAILABLE && !caps);
    CHECK(llvtp_theory_backend_caps_v1(str("unknown"), theory, &caps) == LLVTP_E_THEORY && !caps);
    CHECK(llvtp_theory_backend_caps_v1(str("lean4"), str("llvtp"), &caps) == LLVTP_OK);
    CHECK(llvtp_backend_caps_v1(str("llvtp"), &old) == LLVTP_OK && old == caps);
}

static void check_proofs(llvtp_env *env, llvtp_str theory, llvtp_str toolchain, llvtp_str certificate,
                         llvtp_str theorem, uint32_t format) {
    llvtp_str wrong = str("llvtp");
    llvtp_check_options_v1 options = {
        .struct_size = sizeof(options), .backends = &wrong, .backend_count = 1,
        .toolchain = toolchain, .required = &theorem, .required_count = 1,
    };
    llvtp_report *report = NULL;
    CHECK(llvtp_check_v1(env, &options, &report) == LLVTP_E_UNAVAILABLE && !report);
    diagnostic(env, "llvtp");
    CHECK(llvtp_check_v1(env, NULL, &report) == LLVTP_E_UNAVAILABLE && !report);
    diagnostic(env, "has to be given");
    if (toolchain.len == 1 && toolchain.ptr[0] == '-') return;
    options.backend_count = 0;
    CHECK(llvtp_check_v1(env, &options, &report) == LLVTP_OK && report);
    llvtp_str from_report;
    CHECK(llvtp_report_certificate_v1(report, &from_report) == LLVTP_OK);
    same(from_report, certificate);
    CHECK(llvtp_certificate_validate_v1(env, from_report) == LLVTP_OK);
    llvtp_buf ty;
    llvtp_str empty = str("");
    CHECK(llvtp_check_type_v1(env, report, NULL, format, empty, &ty) == LLVTP_E_UNSUPPORTED);
    CHECK(!ty.ptr && !ty.len);
    CHECK(llvtp_check_proof_v1(env, report, NULL, format, empty, empty) == LLVTP_E_UNSUPPORTED);
    CHECK(llvtp_check_defeq_v1(env, report, NULL, format, empty, empty) == LLVTP_E_UNSUPPORTED);
    CHECK(llvtp_report_free_v1(report) == LLVTP_OK);

    llvtp_str absent = str("Lists.absent");
    options.required = &absent;
    options.backends = &theory;
    options.backend_count = 1;
    CHECK(llvtp_check_v1(env, &options, &report) == LLVTP_E_REFUSED && report);
    size_t count;
    CHECK(llvtp_report_diag_count_v1(report, &count) == LLVTP_OK && count);
    CHECK(llvtp_report_certificate_v1(report, &from_report) == LLVTP_E_STATE);
    CHECK(llvtp_report_free_v1(report) == LLVTP_OK);
}

/* Change one version in a copy of an export or certificate. */
static void replace(llvtp_buf input, const char *old, const char *new_value) {
    size_t len = strlen(old);
    CHECK(len == strlen(new_value));
    for (size_t i = 0; i + len <= input.len; i++) {
        if (!memcmp(input.ptr + i, old, len)) {
            memcpy(input.ptr + i, new_value, len);
            return;
        }
    }
    CHECK(0);
}

int main(int argc, char **argv) {
    CHECK(argc == 10);
    int rocq = strcmp(argv[1], "rocq") == 0;
    llvtp_str theory = str(argv[1]), file = str(argv[2]), scratch = str(argv[7]);
    llvtp_str toolchain = str(argv[8]);
    llvtp_buf input = read_file(argv[2]), container = read_file(argv[3]), cert = read_file(argv[4]);
    llvtp_buf other = read_file(argv[5]), other_cert = read_file(argv[6]);
    llvtp_str theorem = str(rocq ? "Lists.append_assoc" : "Lists.append-assoc");
    uint32_t format = rocq ? LLVTP_FORMAT_ROCQ_EXPORT : LLVTP_FORMAT_AGDA_EXPORT;
    uint32_t source = rocq ? LLVTP_FORMAT_ROCQ_SOURCE : LLVTP_FORMAT_AGDA_SOURCE;
    uint32_t wrong = rocq ? LLVTP_FORMAT_AGDA_EXPORT : LLVTP_FORMAT_ROCQ_EXPORT;
    const char *version = rocq ? "9.3.1" : "2.9.0";

    arguments(theory);
    llvtp_env *env = NULL;
    llvtp_theory_options_v1 profile = {.struct_size = sizeof(profile), .theory = theory};
    llvtp_env_options_v1 limits = {.struct_size = sizeof(limits), .max_terms = 1};
    CHECK(llvtp_env_create_for_theory_v1(&profile, &limits, &env) == LLVTP_OK);
    CHECK(llvtp_env_import_file_v1(env, format, file) == LLVTP_E_LIMIT);
    diagnostic(env, "limit");
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);
    limits.max_terms = 0;
    limits.max_memory = 1;
    CHECK(llvtp_env_create_for_theory_v1(&profile, &limits, &env) == LLVTP_OK);
    CHECK(llvtp_env_import_v1(env, format, input.ptr, input.len) == LLVTP_E_LIMIT);
    diagnostic(env, "memory");
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);

    CHECK(llvtp_env_create_for_theory_v1(&profile, NULL, &env) == LLVTP_OK);
    CHECK(llvtp_env_import_file_v1(env, format, str(".")) == LLVTP_E_IO);
    CHECK(llvtp_certificate_validate_v1(env, bytes(cert)) == LLVTP_E_STATE);
    CHECK(llvtp_env_import_v1(env, LLVTP_FORMAT_CONTAINER, other.ptr, other.len) == LLVTP_E_LINK);
    CHECK(llvtp_env_import_v1(env, wrong, input.ptr, input.len) == LLVTP_E_ARGUMENT);
    CHECK(llvtp_env_import_v1(env, source, input.ptr, input.len) == LLVTP_E_ARGUMENT);
    CHECK(llvtp_env_import_v1(env, LLVTP_FORMAT_LEAN4_EXPORT, input.ptr, input.len) == LLVTP_E_ARGUMENT);
    CHECK(llvtp_env_import_v1(env, format, input.ptr, input.len - 1) == LLVTP_E_FORMAT);
    diagnostic(env, "line");
    replace(input, "1.0", "0.1");
    CHECK(llvtp_env_import_v1(env, format, input.ptr, input.len) == LLVTP_E_VERSION);
    replace(input, "0.1", "1.0");
    replace(input, version, "0.0.0");
    CHECK(llvtp_env_import_v1(env, format, input.ptr, input.len) == LLVTP_E_THEORY);
    replace(input, "0.0.0", version);
    llvtp_buf out;
    CHECK(llvtp_export_v1(env, source, &out) == LLVTP_E_STATE && !out.ptr);
    CHECK(llvtp_env_import_v1(env, format, input.ptr, input.len) == LLVTP_OK);
    CHECK(llvtp_export_v1(env, LLVTP_FORMAT_CONTAINER, &out) == LLVTP_OK);
    same(bytes(container), bytes(out));
    CHECK(llvtp_buf_free_v1(&out) == LLVTP_OK);
    CHECK(llvtp_certificate_validate_v1(env, bytes(cert)) == LLVTP_OK);
    CHECK(llvtp_certificate_validate_v1(env, bytes(other_cert)) == LLVTP_E_STATE);
    CHECK(llvtp_certificate_validate_v1(env, str("garbage")) == LLVTP_E_FORMAT);
    replace(cert, version, "0.0.0");
    CHECK(llvtp_certificate_validate_v1(env, bytes(cert)) == LLVTP_E_UNSUPPORTED);
    replace(cert, "0.0.0", version);
    if (rocq) {
        /* The test driver also sets LLVTP_ROCQ_EXPORTER. Only the path in
         * the profile can enable checking from C. */
        llvtp_check_options_v1 options = {.struct_size = sizeof(options), .toolchain = toolchain};
        llvtp_report *report = NULL;
        CHECK(llvtp_check_v1(env, &options, &report) == LLVTP_E_UNAVAILABLE && !report);
        diagnostic(env, "exporter");
        if (toolchain.len != 1 || toolchain.ptr[0] != '-') {
            llvtp_env *unconfigured = NULL;
            profile.rocq_exporter = str(".");
            CHECK(llvtp_env_create_for_theory_v1(&profile, NULL, &unconfigured) == LLVTP_OK);
            CHECK(llvtp_env_import_file_v1(unconfigured, format, file) == LLVTP_OK);
            CHECK(llvtp_check_v1(unconfigured, &options, &report) == LLVTP_E_UNAVAILABLE && !report);
            diagnostic(unconfigured, "missing Rocq exporter");
            CHECK(llvtp_env_free_v1(unconfigured) == LLVTP_OK);
        }
    }
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);

    profile.rocq_exporter = str(argv[9]);
    CHECK(llvtp_env_create_for_theory_v1(&profile, NULL, &env) == LLVTP_OK);
    CHECK(llvtp_env_import_file_v1(env, LLVTP_FORMAT_CONTAINER, str(argv[3])) == LLVTP_OK);
    CHECK(llvtp_export_v1(env, format, &out) == LLVTP_E_ARGUMENT && !out.ptr && !out.len);
    CHECK(llvtp_export_v1(env, LLVTP_FORMAT_LEAN4_EXPORT, &out) == LLVTP_E_ARGUMENT);
    CHECK(llvtp_export_v1(env, source, &out) == LLVTP_OK);
    CHECK(contains(bytes(out), rocq ? "Theorem append_assoc" : "append-assoc :"));
    CHECK(llvtp_export_file_v1(env, source, scratch) == LLVTP_OK);
    CHECK(llvtp_export_file_v1(env, wrong, scratch) == LLVTP_E_ARGUMENT);
    llvtp_buf saved = read_file(argv[7]);
    same(bytes(saved), bytes(out));
    free(saved.ptr);
    CHECK(llvtp_buf_free_v1(&out) == LLVTP_OK);
    check_proofs(env, theory, toolchain, bytes(cert), theorem, format);
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);

    free(input.ptr);
    free(container.ptr);
    free(cert.ptr);
    free(other.ptr);
    free(other_cert.ptr);
    return 0;
}
