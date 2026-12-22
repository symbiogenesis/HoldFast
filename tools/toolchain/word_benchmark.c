/* SPDX-License-Identifier: Apache-2.0 */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include "counter.h"

enum { BATCH = 1024, SAMPLES = 7 };
typedef struct holdfast_span_byte Span;
typedef struct holdfast_WordTable Table;
extern int count_word(unsigned char *, Table *, Span *, Span *);
#ifdef TRACK_STORES
extern unsigned long copied;
#endif

struct Trial {
    Table table;
    unsigned char bytes[4];
    int result;
};

static struct Trial trials[BATCH];

static int64_t now(void) {
    struct timespec stamp;
    if (clock_gettime(CLOCK_MONOTONIC, &stamp)) return -1;
    return stamp.tv_sec * INT64_C(1000000000) + stamp.tv_nsec;
}

static int sample(int scenario, int warmup) {
    Span keys = {0, 0, 3, 1, 1, 1}, word = {3, 3, 1, 1, 1, 0};
    const Table full = {3, {0, 2, 1}, {2, 1, 1}};
    const Table empty = {0};
    for (int i = 0; i < BATCH; ++i) {
        trials[i].table = scenario ? full : empty;
        memcpy(trials[i].bytes, scenario == 0 ? "---a" : scenario == 1 ? "abcc" : "abcd", 4);
    }
#ifdef TRACK_STORES
    copied = 0;
#endif
    int64_t start = now();
    for (int i = 0; i < BATCH; ++i) {
        struct Trial *t = &trials[i];
        t->result = count_word(t->bytes, &t->table, &keys, &word);
    }
    int64_t end = now();
    if (start < 0 || end < start) return 1;
    for (int i = 0; i < BATCH; ++i) {
        struct Trial *t = &trials[i];
        Table v = t->table;
        if (t->result != (scenario == 2 ? HF_TAG_Update_EntriesFull : HF_TAG_Update_Counted) ||
            memcmp(t->bytes, scenario == 0 ? "a--a" : scenario == 1 ? "abcc" : "abcd", 4) ||
            v.Written != (scenario ? 3UL : 1UL) || v.First.Offset || v.First.Count != 1 ||
            v.First.Length != (scenario ? 2UL : 1UL) || v.Second.Offset != (scenario ? 2UL : 0UL) ||
            v.Second.Length != (scenario ? 1UL : 0UL) ||
            v.Second.Count != (scenario == 0 ? 0UL : scenario == 1 ? 2UL : 1UL)) return 2;
    }
#ifdef TRACK_STORES
    if (copied != (scenario ? 0UL : BATCH)) return 3;
    if (!warmup) printf("%d %lu\n", scenario, copied);
#else
    if (!warmup) printf("%d %lld\n", scenario, (long long)(end - start));
#endif
    return 0;
}

int main(void) {
    printf("%d %d %zu %zu\n", BATCH, SAMPLES, sizeof(Table), sizeof(Span));
    for (int round = 0; round <= SAMPLES; ++round) {
        for (int i = 0; i < 3; ++i) {
            int status = sample((i + round) % 3, round == 0);
            if (status) return status;
        }
    }
    return 0;
}
