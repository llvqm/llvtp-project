/* Uses the ABI the way a client would. Prints nothing if all is well.
 *
 * Usage: smoke CORE_EXPORT FORGED_EXPORT TOOLCHAIN SCRATCH_FILE
 * TOOLCHAIN may be "-" to leave out what needs an installed Lean. */
#include <llvtp.h>

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(condition)                                                       \
    do {                                                                       \
        if (!(condition)) {                                                    \
            fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, #condition);    \
            exit(1);                                                           \
        }                                                                      \
    } while (0)

/* The layout is part of the ABI. */
_Static_assert(sizeof(llvtp_str) == 2 * sizeof(void *), "llvtp_str");
_Static_assert(sizeof(llvtp_buf) == 2 * sizeof(void *), "llvtp_buf");
_Static_assert(sizeof(llvtp_env_options_v1) == 32, "llvtp_env_options_v1");
_Static_assert(offsetof(llvtp_env_options_v1, max_terms) == 16, "max_terms");
_Static_assert(offsetof(llvtp_env_options_v1, max_memory) == 24, "max_memory");
#if UINTPTR_MAX == UINT64_MAX
_Static_assert(sizeof(llvtp_axiom_v1) == 32, "llvtp_axiom_v1");
_Static_assert(sizeof(llvtp_check_options_v1) == 80, "llvtp_check_options_v1");
_Static_assert(offsetof(llvtp_check_options_v1, backends) == 8, "backends");
_Static_assert(offsetof(llvtp_check_options_v1, toolchain) == 24, "toolchain");
_Static_assert(offsetof(llvtp_check_options_v1, axioms) == 40, "axioms");
_Static_assert(offsetof(llvtp_check_options_v1, required) == 56, "required");
_Static_assert(offsetof(llvtp_check_options_v1, timeout_ms) == 72, "timeout_ms");
#endif

static llvtp_str str(const char *text) {
    llvtp_str out = {(const uint8_t *)text, strlen(text)};
    return out;
}

static int contains(llvtp_str text, const char *part) {
    size_t len = strlen(part);
    for (size_t at = 0; at + len <= text.len; at++)
        if (memcmp(text.ptr + at, part, len) == 0) return 1;
    return 0;
}

static llvtp_buf read_file(const char *path) {
    FILE *file = fopen(path, "rb");
    CHECK(file != NULL);
    CHECK(fseek(file, 0, SEEK_END) == 0);
    long len = ftell(file);
    CHECK(len > 0);
    rewind(file);
    llvtp_buf out = {malloc((size_t)len), (size_t)len};
    CHECK(out.ptr != NULL && fread(out.ptr, 1, out.len, file) == out.len);
    fclose(file);
    return out;
}

static llvtp_env *load(uint32_t format, llvtp_buf data) {
    llvtp_env *env = NULL;
    CHECK(llvtp_env_create_v1(NULL, &env) == LLVTP_OK && env != NULL);
    CHECK(llvtp_env_import_v1(env, format, data.ptr, data.len) == LLVTP_OK);
    return env;
}

static void check_arguments(void) {
    uint32_t major = 9, minor = 9;
    CHECK(llvtp_abi_version_v1(&major, &minor) == LLVTP_OK);
    CHECK(major == LLVTP_ABI_MAJOR && minor == LLVTP_ABI_MINOR);
    CHECK(llvtp_abi_version_v1(NULL, &minor) == LLVTP_E_ARGUMENT);

    llvtp_str name;
    CHECK(llvtp_status_string_v1(LLVTP_E_REFUSED, &name) == LLVTP_OK);
    CHECK(contains(name, "LLVTP_E_REFUSED"));
    CHECK(llvtp_status_string_v1(12345, &name) == LLVTP_E_ARGUMENT);
    CHECK(name.ptr == NULL && name.len == 0);

    uint64_t caps = 99;
    CHECK(llvtp_backend_caps_v1(str("nanoda"), &caps) == LLVTP_OK);
    CHECK(caps == (LLVTP_CAP_REPORTS_COUNT | LLVTP_CAP_ENFORCES_AXIOMS));
    CHECK(llvtp_backend_caps_v1(str("other"), &caps) == LLVTP_E_UNAVAILABLE && caps == 0);
    llvtp_str bad = {NULL, 3};
    CHECK(llvtp_backend_caps_v1(bad, &caps) == LLVTP_E_ARGUMENT);
    CHECK(llvtp_backend_caps_v1(str("\xff"), &caps) == LLVTP_E_ARGUMENT);

    CHECK(llvtp_env_create_v1(NULL, NULL) == LLVTP_E_ARGUMENT);
    /* Structs that are too small, and larger ones with and without content. */
    struct {
        llvtp_env_options_v1 known;
        uint64_t later;
    } options;
    memset(&options, 0, sizeof options);
    llvtp_env *env = (llvtp_env *)&options;
    CHECK(llvtp_env_create_v1(&options.known, &env) == LLVTP_E_ARGUMENT && env == NULL);
    options.known.struct_size = sizeof options;
    CHECK(llvtp_env_create_v1(&options.known, &env) == LLVTP_OK);
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);
    options.later = 1;
    CHECK(llvtp_env_create_v1(&options.known, &env) == LLVTP_E_ARGUMENT);
    /* The struct of ABI 0.1 ended before max_memory. */
    options.known.struct_size = 24;
    CHECK(llvtp_env_create_v1(&options.known, &env) == LLVTP_OK);
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);
    options.known.struct_size = 23;
    CHECK(llvtp_env_create_v1(&options.known, &env) == LLVTP_E_ARGUMENT);

    llvtp_report *report = (llvtp_report *)&options;
    CHECK(llvtp_check_v1(NULL, NULL, &report) == LLVTP_E_ARGUMENT && report == NULL);
    llvtp_buf buf = {(uint8_t *)&options, 1};
    CHECK(llvtp_export_v1(NULL, LLVTP_FORMAT_CONTAINER, &buf) == LLVTP_E_ARGUMENT);
    CHECK(buf.ptr == NULL && buf.len == 0);
    llvtp_status outcome = LLVTP_OK;
    CHECK(llvtp_report_outcome_v1(NULL, &outcome) == LLVTP_E_ARGUMENT);
    CHECK(outcome != LLVTP_OK);

    CHECK(llvtp_env_free_v1(NULL) == LLVTP_OK);
    CHECK(llvtp_report_free_v1(NULL) == LLVTP_OK);
    CHECK(llvtp_buf_free_v1(NULL) == LLVTP_OK);
    CHECK(llvtp_buf_free_v1(&buf) == LLVTP_OK);
}

static void check_modules(llvtp_buf core, llvtp_buf forged) {
    llvtp_env_options_v1 options = {.struct_size = sizeof options, .max_terms = 10};
    llvtp_env *env;
    CHECK(llvtp_env_create_v1(&options, &env) == LLVTP_OK);
    llvtp_buf buf;
    CHECK(llvtp_export_v1(env, LLVTP_FORMAT_CONTAINER, &buf) == LLVTP_E_STATE);
    CHECK(llvtp_env_import_v1(env, LLVTP_FORMAT_LEAN4_EXPORT, core.ptr, core.len) ==
          LLVTP_E_LIMIT);
    size_t count;
    llvtp_str message;
    CHECK(llvtp_env_diag_count_v1(env, &count) == LLVTP_OK && count == 1);
    CHECK(llvtp_env_diag_get_v1(env, 0, &message) == LLVTP_OK && contains(message, "limit"));
    CHECK(llvtp_env_diag_get_v1(env, 1, &message) == LLVTP_E_ARGUMENT);
    CHECK(llvtp_env_import_v1(env, 77, core.ptr, core.len) == LLVTP_E_ARGUMENT);
    CHECK(llvtp_env_import_v1(env, LLVTP_FORMAT_CONTAINER, core.ptr, core.len) ==
          LLVTP_E_FORMAT);
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);
    options.max_terms = 0;
    options.max_memory = 10000;
    CHECK(llvtp_env_create_v1(&options, &env) == LLVTP_OK);
    CHECK(llvtp_env_import_v1(env, LLVTP_FORMAT_LEAN4_EXPORT, core.ptr, core.len) ==
          LLVTP_E_LIMIT);
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);

    env = load(LLVTP_FORMAT_LEAN4_EXPORT, core);
    CHECK(llvtp_export_v1(env, LLVTP_FORMAT_CONTAINER, &buf) == LLVTP_OK);
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);

    env = load(LLVTP_FORMAT_CONTAINER, buf);
    llvtp_buf again, text;
    /* What does not fit leaves the environment as it was. */
    CHECK(llvtp_env_import_v1(env, LLVTP_FORMAT_CONTAINER, buf.ptr, buf.len) == LLVTP_E_LINK);
    CHECK(llvtp_env_import_v1(env, LLVTP_FORMAT_LEAN4_EXPORT, forged.ptr, forged.len) ==
          LLVTP_E_LINK);
    CHECK(llvtp_env_diag_get_v1(env, 0, &message) == LLVTP_OK && contains(message, "Nat.add"));
    /* An export of what is there adds nothing. */
    CHECK(llvtp_env_import_v1(env, LLVTP_FORMAT_LEAN4_EXPORT, core.ptr, core.len) == LLVTP_OK);
    CHECK(llvtp_export_v1(env, LLVTP_FORMAT_CONTAINER, &again) == LLVTP_OK);
    CHECK(again.len == buf.len && memcmp(again.ptr, buf.ptr, buf.len) == 0);
    CHECK(llvtp_export_v1(env, LLVTP_FORMAT_LEAN4_EXPORT, &text) == LLVTP_OK);
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);
    CHECK(llvtp_env_free_v1(load(LLVTP_FORMAT_LEAN4_EXPORT, text)) == LLVTP_OK);

    again.ptr[again.len / 2] ^= 1;
    CHECK(llvtp_env_create_v1(NULL, &env) == LLVTP_OK);
    CHECK(llvtp_env_import_v1(env, LLVTP_FORMAT_CONTAINER, again.ptr, again.len) ==
          LLVTP_E_DIGEST);
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);

    CHECK(llvtp_buf_free_v1(&buf) == LLVTP_OK && buf.ptr == NULL);
    CHECK(llvtp_buf_free_v1(&again) == LLVTP_OK);
    CHECK(llvtp_buf_free_v1(&text) == LLVTP_OK);
}

static void check_files(const char *core, const char *scratch) {
    llvtp_env *env;
    llvtp_buf left, right;
    CHECK(llvtp_env_create_v1(NULL, &env) == LLVTP_OK);
    CHECK(llvtp_env_import_file_v1(env, LLVTP_FORMAT_LEAN4_EXPORT, str("missing")) == LLVTP_E_IO);
    llvtp_str message, bad = {NULL, 1};
    CHECK(llvtp_env_diag_get_v1(env, 0, &message) == LLVTP_OK && contains(message, "missing"));
    CHECK(llvtp_env_import_file_v1(env, LLVTP_FORMAT_CONTAINER, bad) == LLVTP_E_ARGUMENT);
    CHECK(llvtp_env_import_file_v1(env, 77, str(core)) == LLVTP_E_ARGUMENT);
    CHECK(llvtp_export_file_v1(env, LLVTP_FORMAT_CONTAINER, str(scratch)) == LLVTP_E_STATE);
    CHECK(fopen(scratch, "rb") == NULL);

    CHECK(llvtp_env_import_file_v1(env, LLVTP_FORMAT_LEAN4_EXPORT, str(core)) == LLVTP_OK);
    CHECK(llvtp_export_file_v1(env, LLVTP_FORMAT_CONTAINER, str(scratch)) == LLVTP_OK);
    CHECK(llvtp_export_v1(env, LLVTP_FORMAT_CONTAINER, &left) == LLVTP_OK);
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);
    CHECK(llvtp_env_create_v1(NULL, &env) == LLVTP_OK);
    CHECK(llvtp_env_import_file_v1(env, LLVTP_FORMAT_CONTAINER, str(scratch)) == LLVTP_OK);
    CHECK(llvtp_export_v1(env, LLVTP_FORMAT_CONTAINER, &right) == LLVTP_OK);
    CHECK(left.len == right.len && memcmp(left.ptr, right.ptr, left.len) == 0);
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);
    CHECK(llvtp_env_free_v1(NULL) == LLVTP_OK);
    CHECK(llvtp_buf_free_v1(&left) == LLVTP_OK && llvtp_buf_free_v1(&right) == LLVTP_OK);
    CHECK(remove(scratch) == 0);
}

static void check_proofs(llvtp_buf core, llvtp_buf forged, const char *toolchain) {
    llvtp_str backends[] = {str("leanchecker"), str("nanoda")};
    llvtp_str required[] = {str("funext")};
    llvtp_check_options_v1 options = {
        .struct_size = sizeof options,
        .backends = backends,
        .backend_count = 2,
        .toolchain = str(toolchain),
        .required = required,
        .required_count = 1,
    };
    llvtp_env *env = load(LLVTP_FORMAT_LEAN4_EXPORT, core);
    llvtp_report *report;
    llvtp_status outcome;
    llvtp_str text;
    size_t count;
    uint8_t digest[32], zero[32] = {0};
    CHECK(llvtp_check_v1(env, &options, &report) == LLVTP_OK);
    CHECK(llvtp_report_outcome_v1(report, &outcome) == LLVTP_OK && outcome == LLVTP_OK);
    CHECK(llvtp_report_module_v1(report, digest) == LLVTP_OK);
    CHECK(memcmp(digest, zero, 32) != 0);
    CHECK(llvtp_report_certificate_v1(report, &text) == LLVTP_OK);
    CHECK(contains(text, "checker nanoda") && contains(text, " propext\n"));
    CHECK(llvtp_report_diag_count_v1(report, &count) == LLVTP_OK && count == 0);
    CHECK(llvtp_report_free_v1(report) == LLVTP_OK);
    CHECK(llvtp_check_v1(env, NULL, &report) == LLVTP_OK);
    CHECK(llvtp_report_free_v1(report) == LLVTP_OK);

    options.flags = LLVTP_CHECK_NO_DEFAULT_AXIOMS;
    CHECK(llvtp_check_v1(env, &options, &report) == LLVTP_E_REFUSED && report != NULL);
    CHECK(llvtp_report_outcome_v1(report, &outcome) == LLVTP_OK);
    CHECK(outcome == LLVTP_E_REFUSED);
    CHECK(llvtp_report_certificate_v1(report, &text) == LLVTP_E_STATE);
    CHECK(llvtp_report_diag_get_v1(report, 0, &text) == LLVTP_OK && text.len > 0);
    CHECK(llvtp_report_free_v1(report) == LLVTP_OK);
    llvtp_axiom_v1 axioms[] = {{str("propext"), str("")}, {str("Quot.sound"), str("")}};
    options.axioms = axioms;
    options.axiom_count = 2;
    CHECK(llvtp_check_v1(env, &options, &report) == LLVTP_OK);
    CHECK(llvtp_report_free_v1(report) == LLVTP_OK);
    axioms[0].digest = str("sha256:0");
    CHECK(llvtp_check_v1(env, &options, &report) == LLVTP_E_ARGUMENT && report == NULL);
    options.flags = 64;
    CHECK(llvtp_check_v1(env, &options, &report) == LLVTP_E_ARGUMENT);
    options.flags = 0;
    options.axiom_count = 0;
    options.toolchain = str("0.0.0");
    CHECK(llvtp_check_v1(env, &options, &report) == LLVTP_E_UNAVAILABLE && report == NULL);
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);

    env = load(LLVTP_FORMAT_LEAN4_EXPORT, forged);
    CHECK(llvtp_check_v1(env, NULL, &report) == LLVTP_E_REFUSED);
    CHECK(llvtp_report_diag_get_v1(report, 0, &text) == LLVTP_OK);
    CHECK(contains(text, "Nat.add"));
    CHECK(llvtp_report_free_v1(report) == LLVTP_OK);
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);
}

int main(int argc, char **argv) {
    CHECK(argc == 5);
    llvtp_buf core = read_file(argv[1]), forged = read_file(argv[2]);
    check_arguments();
    check_modules(core, forged);
    check_files(argv[1], argv[4]);
    if (strcmp(argv[3], "-") != 0) check_proofs(core, forged, argv[3]);
    free(core.ptr);
    free(forged.ptr);
    return 0;
}
