/* SPDX-License-Identifier: Apache-2.0 */
/* Exercise each selector on an identical read-only span at a page end.
   The harness may withdraw hardware evidence, never manufacture it. */
#define _GNU_SOURCE
#include <asm/hwcap.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/auxv.h>
#include <sys/mman.h>
#include <unistd.h>

struct answer { uint64_t index, evidence; };
extern struct answer hf_find(const unsigned char *, uint64_t, uint64_t, uint64_t, uint64_t);

int main(void) {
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
