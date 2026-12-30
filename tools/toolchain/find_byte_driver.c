/* SPDX-License-Identifier: Apache-2.0 */
/* Exercise each selector on an identical read-only span at a page end.
   The harness may withdraw hardware evidence, never manufacture it. */
#define _GNU_SOURCE
#include <asm/hwcap.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/mman.h>
#include <unistd.h>

struct answer { uint64_t index, evidence; };
extern struct answer hf_find(const unsigned char *, uint64_t, uint64_t, uint64_t, uint64_t);

/* The [register replay](../../docs/assurance/device-replay.md) uses ordinary
   memory. Check the complete device and output regions after each call. */
struct frame {
    uint32_t status, id, serial, revision, offset, extent;
    uint64_t address;
};
struct page {
    struct frame submit;
    uint32_t cancel, gap;
    struct frame completion;
};
extern void hf_submit(struct page *, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint64_t);
extern void hf_cancel(struct page *, uint32_t);
extern void hf_receive(const struct page *, struct frame *);

static int devices(void) {
    _Static_assert(sizeof(struct frame) == 32 && sizeof(struct page) == 72, "unexpected layout");
    struct page page, expected;
    memset(&page, 0xa5, sizeof(page));
    for (uint32_t n = 1; n <= 256; ++n) {
        struct frame f = {n, UINT32_MAX - n, n, n * 37, n % 64, n + 31, UINT64_C(0xffee00000000) + n};
        expected = page;
        expected.submit = f;
        hf_submit(&page, f.id, n, f.revision, f.offset, f.extent, f.address);
        if (memcmp(&page, &expected, sizeof(page))) return 8;
        expected.cancel = n;
        hf_cancel(&page, n);
        if (memcmp(&page, &expected, sizeof(page))) return 9;
        f.status = n & 1;
        page.completion = expected.completion = f;
        struct { uint64_t lo; struct frame value; uint64_t hi; } result;
        memset(&result, 0x5a, sizeof(result));
        hf_receive(&page, &result.value);
        if (memcmp(&page, &expected, sizeof(page)) || memcmp(&result.value, &f, sizeof(f))
            || result.lo != UINT64_C(0x5a5a5a5a5a5a5a5a) || result.lo != result.hi) return 10;
    }
    return 0;
}

int main(void) {
    int error = devices();
    if (error) return error;
    long page = sysconf(_SC_PAGESIZE);
    if (page < 256) return 1;
    unsigned char *mem = mmap(NULL, 2 * (size_t)page, PROT_NONE,
                              MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) return 2;
    int available = (getauxval(AT_HWCAP) & HWCAP_ASIMD) != 0;
    putchar(available);
    int n;
    while ((n = getchar()) != EOF) {
        int key = getchar();
        unsigned char *base = mem + page - n;
        if (key == EOF || mprotect(mem, page, PROT_READ | PROT_WRITE)) return 3;
        if (n && fread(base, 1, n, stdin) != (size_t)n) return 4;
        if (mprotect(mem, page, PROT_READ)) return 5;
        for (int allow = 0; allow <= 1; ++allow) {
            for (int mode = 0; mode <= 3; ++mode) {
                struct answer r = hf_find(base, n, key, mode, allow && available);
                if (r.index > (uint64_t)n || r.evidence > 255) return 6;
                putchar((int)r.index);
                putchar((int)r.evidence);
            }
        }
    }
    if (munmap(mem, 2 * (size_t)page)) return 7;
    return ferror(stdin) || fflush(stdout) || ferror(stdout);
}
