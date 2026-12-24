/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
#include <string.h>

_Static_assert(sizeof(unsigned long) == 8 && sizeof(int) == 4 &&
               sizeof(struct holdfast_span_byte) == 40, "reviewed LP64 local sizes");

static struct holdfast_span_byte span(unsigned long base, unsigned long length) {
    return (struct holdfast_span_byte){base, base, length, 1, 1, 1};
}

static int restored(struct holdfast_span_byte s, unsigned long base, unsigned long n) {
    return s.cursor == base && s.base == base && s.length == n &&
           s.tag == 1 && s.perm_read == 1 && s.perm_write == 1;
}

struct example {
    unsigned long length;
    unsigned char keys[3], values[3], sorted_keys[3], sorted_values[3], query;
    unsigned long cut;
    int first;
};

static const struct example frozen[] = {
    /* FROZEN_CASES */
};

static int check(unsigned long k, unsigned long v, unsigned long n, unsigned long m,
                 unsigned int pattern, unsigned char query, const struct example *fixture) {
    static const unsigned char alphabet[] = {0, 3, 8, 255};
    static const unsigned char payload[] = {21, 5, 34, 0, 255};
    unsigned char bank[14], expected[14];
    struct holdfast_span_byte keys = span(k, n), values = span(v, m);
    for (unsigned long i = 0; i < sizeof(bank); ++i) bank[i] = (unsigned char)(100 + i);
    for (unsigned long i = 0; i < n; ++i) {
        bank[k + i] = fixture ? fixture->keys[i] : alphabet[pattern % 4];
        pattern /= 4;
    }
    for (unsigned long i = 0; i < m; ++i) bank[v + i] = fixture ? fixture->values[i] : payload[i];
    memcpy(expected, bank, sizeof(bank));
    const int accepted = n == m && n <= 3;
    unsigned long cut = accepted ? 0 : 4;
    int first = -1;
    if (accepted) {
        /* Rank by the original index within a tie, independent of the comparison network. */
        for (unsigned long i = 0; i < n; ++i) {
            unsigned long rank = 0;
            for (unsigned long j = 0; j < n; ++j) {
                rank += bank[k + j] < bank[k + i] || (j < i && bank[k + j] == bank[k + i]);
            }
            expected[k + rank] = bank[k + i];
            expected[v + rank] = bank[v + i];
            cut += bank[k + i] < query;
            if (bank[k + i] == query && first < 0) first = bank[v + i];
        }
    }
    if (fixture && (cut != fixture->cut || first != fixture->first ||
                    memcmp(expected + k, fixture->sorted_keys, n) ||
                    memcmp(expected + v, fixture->sorted_values, m))) return 9;
#ifdef OBSERVE_SETTINGS
    observed = (struct observations){.keys = keys, .values = values};
#endif
    unsigned long result = LookupCut(bank, &keys, &values, query);
    if (result != cut) return 1;
    if (!restored(keys, k, n) || !restored(values, v, m)) return 2;
    if (memcmp(bank, expected, sizeof(bank))) return 3;
#ifdef OBSERVE_SETTINGS
    if (observed.invalid || observed.prepares != 1 || observed.lookups != accepted) return 4;
    if (!accepted && (observed.reads || observed.writes || observed.compares || observed.probes)) return 5;
    if (accepted) {
        const unsigned long pairs[] = {0, 0, 1, 3}, levels[] = {0, 1, 2, 2};
        if (observed.compares != pairs[n] || observed.probes > levels[n] ||
            observed.search_reads != observed.probes) return 6;
    }
    observed = (struct observations){.keys = keys, .values = values};
#endif
    if (accepted) {
        int hit = result < n && holdfast_span_read(bank, &keys, result) == query;
        if (hit != (first >= 0) || (hit && holdfast_span_read(bank, &values, result) != first)) return 7;
    }
    /* Exercise owner reuse after either exit and compare the complete frame again. */
    if (n) {
        expected[k] ^= 0xff;
        holdfast_span_write(bank, &keys, 0, expected[k]);
    }
    if (m) {
        expected[v + m - 1] ^= 0xff;
        holdfast_span_write(bank, &values, m - 1, expected[v + m - 1]);
    }
    if (memcmp(bank, expected, sizeof(bank))) return 8;
    return 0;
}

int main(void) {
    unsigned long accepted = 0, refused = 0;
    const unsigned long examples = sizeof(frozen) / sizeof(frozen[0]);
    for (unsigned long i = 0; i < examples; ++i) {
        const struct example *row = &frozen[i];
        int failure = check(1, 8, row->length, row->length, 0, row->query, row);
        if (failure) {
            fprintf(stderr, "frozen case %lu\n", i);
            return failure;
        }
    }
    for (unsigned long n = 0; n <= 5; ++n) {
        for (unsigned long m = 0; m <= 5; ++m) {
            unsigned long offsets[][2] = {{1, 8}, {8, 1}, {0, n}, {m, 0}};
            int ok = n == m && n <= 3;
            unsigned int patterns = ok ? 1u << (2 * n) : 1;
            for (unsigned int layout = 0; layout < 4; ++layout) {
                for (unsigned int p = 0; p < patterns; ++p) {
                    for (unsigned int q = 0; q < 256; ++q) {
                        int failure = check(offsets[layout][0], offsets[layout][1], n, m, p, (unsigned char)q, NULL);
                        if (failure) {
                            fprintf(stderr, "layout %u, lengths %lu/%lu, pattern %u, query %u\n", layout, n, m, p, q);
                            return failure;
                        }
                        if (ok) ++accepted;
                        else ++refused;
                    }
                }
            }
        }
    }
    printf("%lu frozen, %lu accepted, %lu refused\n", examples, accepted, refused);
    return 0;
}
