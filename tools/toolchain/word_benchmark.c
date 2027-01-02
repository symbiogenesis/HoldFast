/* SPDX-License-Identifier: Apache-2.0 */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include "counter.h"

enum { CALLS_PER_BATCH = 1024, SAMPLES_PER_CASE = 7 };
enum { INSERT, HIT_AT_CAPACITY, REFUSE_AT_CAPACITY, SCENARIO_COUNT };
typedef struct holdfast_span_byte Span;
typedef struct holdfast_WordTable WordTable;
extern int count_word(unsigned char *, WordTable *, Span *, Span *);
#ifdef TRACK_STORES
extern unsigned long copied;
#endif

struct Trial {
    WordTable table;
    unsigned char bytes[4];
    int result;
};

static struct Trial trials[CALLS_PER_BATCH];

static int same_span(Span a, Span b) {
    return a.cursor == b.cursor && a.base == b.base && a.length == b.length &&
           a.tag == b.tag && a.perm_read == b.perm_read && a.perm_write == b.perm_write;
}

#ifndef TRACK_STORES
static int64_t monotonic_ns(void) {
    struct timespec stamp;
    if (clock_gettime(CLOCK_MONOTONIC, &stamp)) return -1;
    return stamp.tv_sec * INT64_C(1000000000) + stamp.tv_nsec;
}
#endif

static int run_batch(int scenario, int is_warmup) {
    Span keys = {0, 0, 3, 1, 1, 1}, word = {3, 3, 1, 1, 1, 0};
    const Span initial_keys = keys, initial_word = word;
    const WordTable full = {3, {0, 2, 1}, {2, 1, 1}};
    const WordTable empty = {0};
    for (int i = 0; i < CALLS_PER_BATCH; ++i) {
        trials[i].table = scenario != INSERT ? full : empty;
        memcpy(trials[i].bytes, scenario == INSERT ? "---a" : scenario == HIT_AT_CAPACITY ? "abcc" : "abcd", 4);
        if (!holdfast_utf8_valid(trials[i].bytes + word.cursor, word.length)) return 4;
    }
#ifdef TRACK_STORES
    copied = 0;
#else
    int64_t start_ns = monotonic_ns();
#endif
    for (int i = 0; i < CALLS_PER_BATCH; ++i) {
        struct Trial *trial = &trials[i];
        trial->result = count_word(trial->bytes, &trial->table, &keys, &word);
    }
#ifndef TRACK_STORES
    int64_t end_ns = monotonic_ns();
    if (start_ns < 0 || end_ns <= start_ns) return 1;
#endif
    if (!same_span(keys, initial_keys) || !same_span(word, initial_word)) return 5;
    for (int i = 0; i < CALLS_PER_BATCH; ++i) {
        struct Trial *trial = &trials[i];
        WordTable updated = trial->table;
        if (trial->result != (scenario == REFUSE_AT_CAPACITY ? HF_TAG_Update_EntriesFull : HF_TAG_Update_Counted) ||
            memcmp(trial->bytes, scenario == INSERT ? "a--a" : scenario == HIT_AT_CAPACITY ? "abcc" : "abcd", 4) ||
            updated.Written != (scenario != INSERT ? 3UL : 1UL) || updated.First.Offset || updated.First.Count != 1 ||
            updated.First.Length != (scenario != INSERT ? 2UL : 1UL) || updated.Second.Offset != (scenario != INSERT ? 2UL : 0UL) ||
            updated.Second.Length != (scenario != INSERT ? 1UL : 0UL) ||
            updated.Second.Count != (scenario == INSERT ? 0UL : scenario == HIT_AT_CAPACITY ? 2UL : 1UL)) return 2;
    }
#ifdef TRACK_STORES
    if (copied != (scenario != INSERT ? 0UL : CALLS_PER_BATCH)) return 3;
    if (!is_warmup) printf("%d %lu\n", scenario, copied);
#else
    if (!is_warmup) printf("%d %lld\n", scenario, (long long)(end_ns - start_ns));
#endif
    return 0;
}

int main(void) {
    printf("%d %d %zu %zu\n", CALLS_PER_BATCH, SAMPLES_PER_CASE, sizeof(WordTable), sizeof(Span));
    for (int round = 0; round <= SAMPLES_PER_CASE; ++round) {
        for (int i = 0; i < SCENARIO_COUNT; ++i) {
            int status = run_batch((i + round) % SCENARIO_COUNT, round == 0);
            if (status) return status;
        }
    }
    return 0;
}
