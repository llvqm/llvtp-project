#ifndef LLVTP_TEST_CLIENT_H
#define LLVTP_TEST_CLIENT_H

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

#endif
