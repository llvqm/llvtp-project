/* Uses the ABI the way a client would. Prints nothing if all is well. It is
 * compiled with the current header and with that of ABI 1.0, so what 1.0 does
 * not have must not be used here.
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
_Static_assert(sizeof(llvtp_term_options_v1) == 16, "llvtp_term_options_v1");
_Static_assert(offsetof(llvtp_term_options_v1, timeout_ms) == 8, "timeout_ms");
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
    /* In a variable, because GCC warns about `minor >= 0`. */
    uint32_t major = 9, minor = 9, needed = LLVTP_ABI_MINOR;
    CHECK(llvtp_abi_version_v1(&major, &minor) == LLVTP_OK);
    CHECK(major == LLVTP_ABI_MAJOR && minor >= needed);
    CHECK(llvtp_abi_version_v1(NULL, &minor) == LLVTP_E_ARGUMENT);

    llvtp_str name;
    CHECK(llvtp_status_string_v1(LLVTP_E_REFUSED, &name) == LLVTP_OK);
    CHECK(contains(name, "LLVTP_E_REFUSED"));
    CHECK(llvtp_status_string_v1(12345, &name) == LLVTP_E_ARGUMENT);
    CHECK(name.ptr == NULL && name.len == 0);

    uint64_t caps = 99;
    CHECK(llvtp_backend_caps_v1(str("nanoda"), &caps) == LLVTP_OK);
    CHECK(caps == (LLVTP_CAP_REPORTS_COUNT | LLVTP_CAP_ENFORCES_AXIOMS));
    CHECK(llvtp_backend_caps_v1(str("llvtp"), &caps) == LLVTP_OK);
    CHECK(caps == (LLVTP_CAP_REPORTS_COUNT | LLVTP_CAP_EXPLAINS_REJECTION));
    CHECK(llvtp_backend_caps_v1(str("other"), &caps) == LLVTP_E_UNAVAILABLE && caps == 0);
    // Only the program has the drafts of other theories.
    CHECK(llvtp_backend_caps_v1(str("rocq"), &caps) == LLVTP_E_UNAVAILABLE && caps == 0);
    CHECK(llvtp_backend_caps_v1(str("agda"), &caps) == LLVTP_E_UNAVAILABLE && caps == 0);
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
    options.known.struct_size = 31;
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

/* An export without declarations. */
#define EMPTY(commit, version)                                                      \
    "{\"meta\":{\"exporter\":{\"name\":\"by hand\",\"version\":\"1\"},"                 \
    "\"format\":{\"version\":\"3.1.0\"},"                                             \
    "\"lean\":{\"githash\":\"" commit "\",\"version\":\"" version "\"}}}\n"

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

    /* What is imported has to be readable again, whatever it was. */
    size_t size = buf.len;
    CHECK(llvtp_buf_free_v1(&buf) == LLVTP_OK);
    options.max_memory = 0;
    options.max_container_bytes = size;
    CHECK(llvtp_env_create_v1(&options, &env) == LLVTP_OK);
    CHECK(llvtp_env_import_v1(env, LLVTP_FORMAT_LEAN4_EXPORT, core.ptr, core.len) == LLVTP_OK);
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);
    options.max_container_bytes = size - 1;
    CHECK(llvtp_env_create_v1(&options, &env) == LLVTP_OK);
    CHECK(llvtp_env_import_v1(env, LLVTP_FORMAT_LEAN4_EXPORT, core.ptr, core.len) ==
          LLVTP_E_LIMIT);
    CHECK(llvtp_export_v1(env, LLVTP_FORMAT_CONTAINER, &buf) == LLVTP_E_STATE);
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);

    /* A module without declarations decides about the revision, also after a failure. */
    const uint8_t *end = memchr(core.ptr, '\n', core.len);
    llvtp_buf empty = {core.ptr, (size_t)(end - core.ptr) + 1};
    int is_new = contains((llvtp_str){empty.ptr, empty.len}, "4.37.0");
    const char *other = is_new ? EMPTY("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9", "4.36.0")
                               : EMPTY("8ace68f13a4e75a6379035dc8cb6366221ca8c1d", "4.37.0");
    env = load(LLVTP_FORMAT_LEAN4_EXPORT, empty);
    for (int round = 0; round < 3; round++) {
        CHECK(llvtp_env_import_v1(env, LLVTP_FORMAT_LEAN4_EXPORT, (const uint8_t *)other,
                                  strlen(other)) == LLVTP_E_LINK);
    }
    CHECK(llvtp_env_import_v1(env, LLVTP_FORMAT_LEAN4_EXPORT, core.ptr, core.len) == LLVTP_OK);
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

/* The metadata of `core` and then `records`, as a term. */
static llvtp_buf term(llvtp_buf core, const char *records) {
    size_t meta = 0;
    while (core.ptr[meta++] != '\n') CHECK(meta < core.len);
    llvtp_buf out = {malloc(meta + strlen(records)), meta + strlen(records)};
    CHECK(out.ptr != NULL);
    memcpy(out.ptr, core.ptr, meta);
    memcpy(out.ptr + meta, records, strlen(records));
    return out;
}

static llvtp_str view(llvtp_buf buf) {
    llvtp_str out = {buf.ptr, buf.len};
    return out;
}

#define NAMES                                                                  \
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Nat\"}}\n"                          \
    "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"succ\"}}\n"                         \
    "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"sorryAx\"}}\n"                      \
    "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"propext\"}}\n"                      \
    "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"unknown\"}}\n"

/* This needs no installed Lean. */
static void check_terms(llvtp_buf core, llvtp_buf forged) {
    const uint32_t lean = LLVTP_FORMAT_LEAN4_EXPORT;
    llvtp_buf nat = term(core, NAMES "{\"const\":{\"name\":1,\"us\":[]},\"ie\":0}\n");
    llvtp_buf four = term(core, NAMES "{\"ie\":0,\"natVal\":\"4\"}\n");
    llvtp_buf five = term(core, NAMES "{\"ie\":0,\"natVal\":\"5\"}\n");
    llvtp_buf next = term(core, NAMES "{\"const\":{\"name\":2,\"us\":[]},\"ie\":0}\n"
                                      "{\"ie\":1,\"natVal\":\"4\"}\n"
                                      "{\"app\":{\"arg\":1,\"fn\":0},\"ie\":2}\n");
    llvtp_buf propext = term(core, NAMES "{\"const\":{\"name\":4,\"us\":[]},\"ie\":0}\n");
    llvtp_buf unknown = term(core, NAMES "{\"const\":{\"name\":5,\"us\":[]},\"ie\":0}\n");
    llvtp_buf sorry = term(core, NAMES "{\"const\":{\"name\":3,\"us\":[0]},\"ie\":0}\n");
    llvtp_buf open = term(core, NAMES "{\"bvar\":0,\"ie\":0}\n");

    llvtp_str backends[] = {str("llvtp")};
    llvtp_check_options_v1 options = {
        .struct_size = sizeof options,
        .backends = backends,
        .backend_count = 1,
        .toolchain = str("missing"),
    };
    llvtp_env *env = load(lean, core);
    llvtp_report *report, *refused;
    llvtp_str message;
    llvtp_buf type, again;
    CHECK(llvtp_check_v1(env, &options, &report) == LLVTP_OK);
    options.flags = LLVTP_CHECK_NO_DEFAULT_AXIOMS;
    CHECK(llvtp_check_v1(env, &options, &refused) == LLVTP_E_REFUSED);

    CHECK(llvtp_check_type_v1(env, report, NULL, lean, view(next), &type) == LLVTP_OK);
    CHECK(llvtp_check_defeq_v1(env, report, NULL, lean, view(type), view(nat)) == LLVTP_OK);
    CHECK(llvtp_check_defeq_v1(env, report, NULL, lean, view(next), view(five)) == LLVTP_OK);
    CHECK(llvtp_check_defeq_v1(env, report, NULL, lean, view(next), view(four)) ==
          LLVTP_E_REJECTED);
    CHECK(llvtp_env_diag_get_v1(env, 0, &message) == LLVTP_OK && contains(message, "not equal"));
    CHECK(llvtp_buf_free_v1(&type) == LLVTP_OK);

    /* What an axiom proves is its type. */
    CHECK(llvtp_check_type_v1(env, report, NULL, lean, view(propext), &type) == LLVTP_OK);
    CHECK(llvtp_check_proof_v1(env, report, NULL, lean, view(type), view(propext)) == LLVTP_OK);
    CHECK(llvtp_check_proof_v1(env, report, NULL, lean, view(type), view(five)) ==
          LLVTP_E_REJECTED);
    CHECK(llvtp_check_proof_v1(env, report, NULL, lean, view(nat), view(five)) ==
          LLVTP_E_REJECTED);

    /* Failures leave nothing to free. */
    llvtp_status (*type_of)(llvtp_env *, const llvtp_report *, const llvtp_term_options_v1 *,
                            uint32_t, llvtp_str, llvtp_buf *) = llvtp_check_type_v1;
    again.ptr = core.ptr;
    CHECK(type_of(env, refused, NULL, lean, view(nat), &again) == LLVTP_E_STATE);
    CHECK(again.ptr == NULL && again.len == 0);
    CHECK(type_of(env, NULL, NULL, lean, view(nat), &again) == LLVTP_E_ARGUMENT);
    CHECK(type_of(NULL, report, NULL, lean, view(nat), &again) == LLVTP_E_ARGUMENT);
    CHECK(type_of(env, report, NULL, lean, view(nat), NULL) == LLVTP_E_ARGUMENT);
    CHECK(type_of(env, report, NULL, LLVTP_FORMAT_CONTAINER, view(nat), &again) ==
          LLVTP_E_ARGUMENT);
    CHECK(type_of(env, report, NULL, 77, view(nat), &again) == LLVTP_E_ARGUMENT);
    CHECK(type_of(env, report, NULL, lean, view(sorry), &again) == LLVTP_E_REFUSED);
    CHECK(llvtp_env_diag_get_v1(env, 0, &message) == LLVTP_OK && contains(message, "sorryAx"));
    CHECK(type_of(env, report, NULL, lean, view(unknown), &again) == LLVTP_E_LINK);
    CHECK(type_of(env, report, NULL, lean, view(open), &again) == LLVTP_E_FORMAT);
    CHECK(type_of(env, report, NULL, lean, view(core), &again) == LLVTP_E_FORMAT);
    CHECK(type_of(env, report, NULL, lean, str(""), &again) == LLVTP_E_FORMAT);

    struct {
        llvtp_term_options_v1 known;
        uint64_t later;
    } asked;
    memset(&asked, 0, sizeof asked);
    CHECK(type_of(env, report, &asked.known, lean, view(nat), &again) == LLVTP_E_ARGUMENT);
    asked.known.struct_size = sizeof asked;
    asked.known.timeout_ms = 100000;
    CHECK(type_of(env, report, &asked.known, lean, view(nat), &again) == LLVTP_OK);
    CHECK(llvtp_buf_free_v1(&again) == LLVTP_OK);
    asked.later = 1;
    CHECK(type_of(env, report, &asked.known, lean, view(nat), &again) == LLVTP_E_ARGUMENT);
    asked.later = 0;
    asked.known.flags = 1;
    CHECK(type_of(env, report, &asked.known, lean, view(nat), &again) == LLVTP_E_ARGUMENT);

    /* The report belongs to the declarations and not to the handle. */
    llvtp_env *other = load(lean, forged);
    CHECK(type_of(other, report, NULL, lean, view(nat), &again) == LLVTP_E_STATE);
    CHECK(llvtp_env_free_v1(other) == LLVTP_OK);
    other = load(lean, core);
    CHECK(type_of(other, report, NULL, lean, view(nat), &again) == LLVTP_OK);
    CHECK(llvtp_buf_free_v1(&again) == LLVTP_OK);

    CHECK(llvtp_env_free_v1(other) == LLVTP_OK && llvtp_env_free_v1(env) == LLVTP_OK);
    CHECK(llvtp_report_free_v1(report) == LLVTP_OK && llvtp_report_free_v1(refused) == LLVTP_OK);
    CHECK(llvtp_buf_free_v1(&type) == LLVTP_OK);
    llvtp_buf made[] = {nat, four, five, next, propext, unknown, sorry, open};
    for (size_t at = 0; at < sizeof made / sizeof *made; at++) free(made[at].ptr);
}

/* An axiom that is given twice must have every digest that is given. */
static void check_axioms(llvtp_buf core) {
    llvtp_str backends[] = {str("llvtp")};
    llvtp_str none = str("");
    llvtp_str right =
        str("sha256:5843de38693e5b5db401001f20d8cb69846e4ee6ad0839f44a1ecaa6ae3238ce");
    llvtp_str wrong =
        str("sha256:0000000000000000000000000000000000000000000000000000000000000000");
    const struct {
        llvtp_str first, second;
        llvtp_status expected;
    } cases[] = {
        {none, none, LLVTP_OK},         {none, right, LLVTP_OK},
        {right, none, LLVTP_OK},        {right, right, LLVTP_OK},
        {none, wrong, LLVTP_E_REFUSED}, {wrong, none, LLVTP_E_REFUSED},
        {right, wrong, LLVTP_E_REFUSED}, {wrong, right, LLVTP_E_REFUSED},
    };
    llvtp_env *env = load(LLVTP_FORMAT_LEAN4_EXPORT, core);
    llvtp_axiom_v1 axioms[] = {
        {str("propext"), none}, {str("propext"), none}, {str("Quot.sound"), none}};
    llvtp_check_options_v1 options = {
        .struct_size = sizeof options,
        .backends = backends,
        .backend_count = 1,
        .axioms = axioms,
    };
    llvtp_report *report;
    for (size_t at = 0; at < sizeof cases / sizeof *cases; at++) {
        axioms[0].digest = cases[at].first;
        axioms[1].digest = cases[at].second;
        options.axiom_count = 3;
        options.flags = LLVTP_CHECK_NO_DEFAULT_AXIOMS;
        CHECK(llvtp_check_v1(env, &options, &report) == cases[at].expected);
        CHECK(llvtp_report_free_v1(report) == LLVTP_OK);
        /* One digest is enough to override the defaults. */
        options.axiom_count = 1;
        options.flags = 0;
        int is_wrong = axioms[0].digest.ptr == wrong.ptr;
        CHECK(llvtp_check_v1(env, &options, &report) == (is_wrong ? LLVTP_E_REFUSED : LLVTP_OK));
        CHECK(llvtp_report_free_v1(report) == LLVTP_OK);
    }
    CHECK(llvtp_env_free_v1(env) == LLVTP_OK);
}

static void check_proofs(llvtp_buf core, llvtp_buf forged, const char *toolchain) {
    llvtp_str backends[] = {str("leanchecker"), str("llvtp"), str("nanoda")};
    llvtp_str required[] = {str("funext")};
    llvtp_check_options_v1 options = {
        .struct_size = sizeof options,
        .backends = backends,
        .backend_count = 3,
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
    CHECK(contains(text, "checker nanoda") && contains(text, "checker llvtp"));
    CHECK(contains(text, " propext\n"));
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
    options.toolchain = str(toolchain);
    backends[1] = str("rocq");
    CHECK(llvtp_check_v1(env, &options, &report) == LLVTP_E_UNAVAILABLE && report == NULL);
    backends[1] = str("agda");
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
    check_terms(core, forged);
    check_axioms(core);
    if (strcmp(argv[3], "-") != 0) check_proofs(core, forged, argv[3]);
    free(core.ptr);
    free(forged.ptr);
    return 0;
}
