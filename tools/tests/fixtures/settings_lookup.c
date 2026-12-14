/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
#include <string.h>

static struct holdfast_span_byte span(unsigned long offset, unsigned long n) {
    return (struct holdfast_span_byte){
        .cursor = offset, .base = offset, .length = n, .tag = 1, .perm_read = 1, .perm_write = 1,
    };
}

static int lookup(unsigned char *bytes, unsigned long n, unsigned char key,
                  unsigned long cut, unsigned long hit) {
    struct holdfast_span_byte keys = span(1, n);
    keys.perm_write = 0;
    unsigned long budget = 0;
    for (unsigned long width = n; width; width /= 2) ++budget;

    reads = 0;
    if (LowerBound(bytes, &keys, key) != cut) return 1;
    if (reads > budget) return 2;
    reads = 0;
    if (BinarySearch(bytes, &keys, key) != hit) return 3;
    if (reads > budget + (cut < n)) return 4;
    return 0;
}

static int scan(unsigned char *bytes, unsigned long n, unsigned char key) {
    struct holdfast_span_byte keys = span(1, n);
    keys.perm_write = 0;
    unsigned long first = 0, unequal = 0;
    while (first < n && bytes[1 + first] != key) ++first;
    while (unequal < n && bytes[1 + unequal] == key) ++unequal;

    reads = 0;
    if (Find(bytes, &keys, key) != first || reads != first + (first < n)) return 6;
    reads = 0;
    if (Any(bytes, &keys, key) != (first < n) || reads != first + (first < n)) return 7;
    reads = 0;
    if (All(bytes, &keys, key) != (unequal == n) || reads != unequal + (unequal < n)) return 8;
    return 0;
}

static int settings(unsigned long n, const unsigned char *before, const unsigned char *ordered,
                    unsigned char query, unsigned long cut, int value) {
    unsigned char bytes[9];
    memcpy(bytes, before, sizeof(bytes));
    if (scan(bytes, n, query) || memcmp(bytes, before, sizeof(bytes))) return 9;
    struct holdfast_span_byte keys = span(1, n), values = span(5, n);
    comparisons = 0;
    if (!Sort(bytes, &keys, &values)) return 10;
    if (comparisons != n * (n == 0 ? 0 : n - 1) / 2) return 11;
    if (memcmp(bytes, ordered, sizeof(bytes))) return 12;
    int failure = lookup(bytes, n, query, cut, value < 0 ? n : cut);
    if (failure) return failure;
    if (value >= 0 && (cut >= n || bytes[5 + cut] != value)) return 5;
    if (scan(bytes, n, query) || memcmp(bytes, ordered, sizeof(bytes))) return 13;
    return 0;
}

int main(void) {
    /* FROZEN_CASES */
    unsigned char bytes[259], before[259];
    for (unsigned long i = 0; i < sizeof(bytes); ++i) bytes[i] = (unsigned char)(i / 2);
    memcpy(before, bytes, sizeof(bytes));
    for (unsigned long n = 0; n <= 257; ++n) {
        for (unsigned int q = 0; q < 256; ++q) {
            unsigned long cut = 0;
            while (cut < n && bytes[1 + cut] < q) ++cut;
            unsigned long hit = cut < n && bytes[1 + cut] == q ? cut : n;
            int failure = lookup(bytes, n, (unsigned char)q, cut, hit);
            if (failure) return failure;
            if (scan(bytes, n, (unsigned char)q) || memcmp(bytes, before, sizeof(bytes))) return 14;
        }
    }
    puts("settings and 66048 search probes passed");
    return 0;
}
