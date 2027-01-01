/* SPDX-License-Identifier: Apache-2.0 */
// The generated filter calls the observation functions before accessing memory.
// [Kernel comparison](../rocq/lending_loop_replay.v#executions)

#include <stdio.h>
#include <stdlib.h>

static unsigned long reads[5], writes[5];
static unsigned int nr, nw;

static void observe_read(unsigned long p) {
    if (nr >= 5 || p >= 7) exit(31);
    reads[nr++] = p;
}

static void observe_write(unsigned long p) {
    if (nw >= 5 || (p >= 7 && p != 8)) exit(32);
    writes[nw++] = p;
}

#include "filter.c"

static void describe(struct holdfast_span_byte s) {
    printf(" %lu %lu %lu %d %d %d", s.cursor, s.base, s.length, s.tag, s.perm_read, s.perm_write);
}

static void trial(unsigned long n, unsigned long mask, unsigned long start, int accept) {
    unsigned char backing[7] = {17,19,31,31,31,31,31};
    struct holdfast_span_byte owner = {2,40,n,1,1,1};
    struct holdfast_result_ByteView__bool result = {0};
    unsigned long k = 97;
    for (unsigned long j = 0; j < n; ++j)
        backing[2 + j] = (mask & (1UL << j)) ? (unsigned char)(12 + j) : 0;
    nr = nw = 0;
    FilterRangeWithOut(backing, &result, &owner, start, accept, &k);

    printf("%lu %lu %lu %d %lu", n, mask, start, accept, k);
    describe(owner);
    printf(" %d %d", result.is_ok, result.err);
    describe(result.ok.Bytes);
    if (result.is_ok && result.ok.Bytes.cursor >= 7) exit(33);
    printf(" %d", result.is_ok ? backing[result.ok.Bytes.cursor] : 0);
    for (unsigned int j = 0; j < 7; ++j) printf(" %d", backing[j]);
    printf(" %u", nr);
    for (unsigned int j = 0; j < nr; ++j) printf(" %lu", reads[j]);
    for (unsigned int j = 0; j < nw; ++j) printf(" %lu", writes[j]);
    putchar('\n');
}

int main(void) {
    for (unsigned long n = 0; n <= 4; ++n)
        for (unsigned long mask = 0; mask < (1UL << n); ++mask)
            for (unsigned long i = 0; i <= n; ++i)
                for (int accept = 0; accept <= 1; ++accept)
                    trial(n, mask, i, accept);
    return 0;
}
