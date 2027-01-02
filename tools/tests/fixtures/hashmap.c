/* SPDX-License-Identifier: Apache-2.0 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct holdfast_span_byte Span;
typedef unsigned char byte;

#define CHECK(expr) do { if (!(expr)) { \
    fprintf(stderr, "line %d: %s\n", __LINE__, #expr); exit(1); \
} } while (0)

static Span storage(unsigned long start, unsigned long length) {
    return (Span){start, start, length, 1, 1, 1};
}

static uint32_t next_random(void) {
    static uint32_t state = 0x395ad28b;
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}

#ifndef BENCHMARK
enum { CAP = 512, KEYS = 2 * CAP + 1 };
static byte arena[9 * CAP + 3];
static Span tags, entries;
static unsigned long count, expected_count;

/* The oracle indexes a fixed universe of distinct keys, independently of the table layout. */
struct Binding { uint32_t key, value; int present; };
static struct Binding model[KEYS];

static void reset(unsigned long capacity) {
    memset(arena, 0xa5, sizeof arena);
    tags = storage(1, capacity);
    entries = storage(CAP + 2, 8 * capacity);
    count = capacity;
    Clear(arena, &tags, &count);
    CHECK(!count);
    for (unsigned i = 0; i < sizeof arena; ++i) {
        CHECK(arena[i] == (0 < i && i <= capacity ? 0 : 0xa5));
    }
    expected_count = 0;
    for (unsigned i = 0; i < KEYS; ++i) {
        uint32_t key = (i / 2) * 65537u;
        model[i] = (struct Binding){i % 2 ? ~key : key, 0, 0};
    }
    model[2].key = 0x80000000;
    model[3].key = 1;
}

static void lookup(unsigned index) {
    struct Binding item = model[index];
    uint32_t value = 0xdeadbeef;
    probes = payload_reads = writes = 0;
    CHECK(Lookup(arena, &tags, &entries, item.key, &value) == item.present);
    CHECK(value == (item.present ? item.value : 0xdeadbeef));
    CHECK(!writes && probes <= tags.length && payload_reads <= 4 * tags.length + 4);
}

static void update(unsigned index, int put, uint32_t value) {
    struct Binding *item = &model[index];
    uint32_t prior = 0x12345678;
    int expected = item->present || (put && expected_count < tags.length);
    probes = payload_reads = writes = 0;
    int ok = put ? Put(arena, &tags, &entries, &count, item->key, value, &prior)
                 : Remove(arena, &tags, &entries, &count, item->key, &prior);
    CHECK(ok == expected && prior == (item->present ? item->value : 0x12345678));
    if (ok && !put) {
        /* At most capacity - 1 more slots to close the gap. Each move copies one pair and tag. */
        CHECK(writes % 9 == 1 && writes / 9 < tags.length);
        CHECK(probes <= 2 * tags.length - 1 + writes / 9 && payload_reads <= 12 * tags.length - 4);
    } else {
        CHECK(probes <= tags.length + put && payload_reads <= 4 * tags.length + 4);
        CHECK(writes == (!ok ? 0UL : item->present ? 4UL : 9UL));
    }
    if (ok) {
        expected_count -= item->present;
        expected_count += put;
        item->present = put;
        item->value = value;
    }
    CHECK(count == expected_count);
    lookup(index);
}

static void collisions(void) {
    /* Same home slot 7 and fingerprint 255. The cluster crosses the end of the span. */
    reset(8);
    uint32_t keys[] = {1059, 2423, 2961, 4325};
    for (unsigned i = 0; i < 4; ++i) model[i].key = keys[i];
    for (unsigned i = 0; i < 3; ++i) update(i, 1, next_random());
    CHECK(arena[8] == 255 && arena[1] == 255 && arena[2] == 255);
    lookup(3);
    CHECK(payload_reads == 12);
    model[4].key = 15; /* Same home, different fingerprint. */
    lookup(4);
    CHECK(!payload_reads && probes == 4);
    update(0, 0, 0);
    CHECK(arena[8] == 255 && arena[1] == 255 && arena[2] == 0);
    update(2, 1, UINT32_MAX);
    update(3, 1, 0);
    CHECK(count == 3);
    for (unsigned i = 0; i < 4; ++i) lookup(i);

    /* A key at its home must stay put while displaced keys beyond it move across the gap. */
    reset(4);
    model[0].key = 1059;
    model[1].key = 0;
    model[2].key = 2423;
    model[3].key = 2961;
    for (unsigned i = 0; i < 4; ++i) update(i, 1, next_random());
    update(0, 0, 0);
    for (unsigned i = 0; i < 4; ++i) lookup(i);
}

static void aligned_keys(void) {
    /* At half load these keys all share their low 16 bits. Guard probe cost without a timer. */
    reset(CAP);
    for (unsigned i = 0; i < CAP; ++i) model[i].key = i << 16;
    for (unsigned i = 0; i < CAP / 2; ++i) update(i, 1, next_random());
    unsigned long reads = 0;
    for (unsigned i = 0; i < CAP; ++i) {
        lookup(i);
        reads += probes;
    }
    CHECK(reads < 4 * CAP);
}

static void history(unsigned capacity) {
    reset(capacity);
    unsigned domain = 2 * capacity + 1;
    for (unsigned i = 0; i <= capacity; ++i) update(i, 1, model[i].key);
    for (unsigned i = 0; i < domain; ++i) update(i, 1, next_random());
    for (unsigned i = 0; i < domain; ++i) update(i, 0, 0);
    CHECK(!count);
    /* Reuse the same backing after draining a full table. */
    for (unsigned i = 0; i < capacity; ++i) update(i, 1, next_random());
    for (unsigned step = 0; step < 4096; ++step) {
        unsigned index = next_random() % domain;
        int put = next_random() & 1;
        update(index, put, next_random());
        if (step % 256 == 255) {
            for (unsigned i = 0; i < domain; ++i) lookup(i);
        }
    }
    CHECK(tags.cursor == 1 && tags.base == 1 && tags.length == capacity);
    CHECK(entries.cursor == CAP + 2 && entries.base == CAP + 2 && entries.length == 8 * capacity);
    CHECK(arena[0] == 0xa5 && arena[1 + capacity] == 0xa5 && arena[CAP + 2 + 8 * capacity] == 0xa5);
}

int main(void) {
    collisions();
    aligned_keys();
    for (unsigned n = 0; n <= 16; ++n) history(n);
    for (unsigned n = 32; n <= CAP; n *= 2) {
        history(n - 1);
        history(n);
    }
    puts("hash map histories passed");
    return 0;
}

#else
#include <time.h>
enum { CALLS = 131072, ROUNDS = 8 };
static byte queries[CALLS];

static int64_t now_ns(void) {
    struct timespec stamp;
    CHECK(!clock_gettime(CLOCK_MONOTONIC, &stamp));
    return stamp.tv_sec * INT64_C(1000000000) + stamp.tv_nsec;
}

static void benchmark(unsigned size) {
    byte hash[9 * 256] = {0}, scan[2 * 256] = {0};
    Span tags = storage(0, 2 * size), entries = storage(256, 16 * size);
    Span keys = storage(0, 2 * size), values = storage(256, 2 * size);
    unsigned long count = 0, live = 0, expected = 0;
    Clear(hash, &tags, &count);
    for (unsigned i = 0; i < size; ++i) {
        uint32_t prior = 0;
        byte old = 0;
        CHECK(Put(hash, &tags, &entries, &count, i, 255 - i, &prior));
        CHECK(BytePut(scan, &keys, &values, &live, i, 255 - i, &old));
    }
    /* Shuffle identical numbers of hits and misses outside the timed interval. */
    for (unsigned i = 0; i < CALLS; ++i) {
        byte k = i % (2 * size);
        unsigned j = next_random() % (i + 1);
        queries[i] = queries[j];
        queries[j] = k;
        if (k < size) expected += 511 - k;
    }
    for (int round = 0; round < ROUNDS; ++round) {
        long long elapsed[2];
        for (int phase = 0; phase < 2; ++phase) {
            int linear = (round + phase) % 2;
            unsigned long sum = 0;
            int64_t start = now_ns();
            if (linear) {
                for (unsigned i = 0; i < CALLS; ++i) {
                    byte value = 0;
                    if (ByteLookup(scan, &keys, &values, live, queries[i], &value)) sum += 256 + value;
                }
            } else {
                for (unsigned i = 0; i < CALLS; ++i) {
                    uint32_t value = 0;
                    if (Lookup(hash, &tags, &entries, queries[i], &value)) sum += 256 + value;
                }
            }
            elapsed[linear] = now_ns() - start;
            CHECK(sum == expected);
        }
        if (round) printf("%u %d %lld %lld\n", size, CALLS, elapsed[0], elapsed[1]);
    }
}

static void benchmark_u32(void) {
    enum { LIVE = 32768, SLOTS = 2 * LIVE, TOTAL = LIVE + ROUNDS * CALLS };
    static byte table[9 * SLOTS];
    static uint32_t stream[TOTAL], shuffled[CALLS];
    Span tags = storage(0, SLOTS), entries = storage(SLOTS, 8 * SLOTS);
    unsigned long count = 0;
    uint32_t prior = 0;
    /* An odd multiplier gives distinct 32-bit keys. Shuffle before taking a moving live window. */
    for (unsigned i = 0; i < TOTAL; ++i) {
        unsigned j = next_random() % (i + 1);
        stream[i] = stream[j];
        stream[j] = i * 0x61c88647u;
    }
    Clear(table, &tags, &count);
    for (unsigned i = 0; i < LIVE; ++i) {
        CHECK(Put(table, &tags, &entries, &count, stream[i], ~stream[i], &prior));
    }
    for (unsigned round = 0; round < ROUNDS; ++round) {
        const uint32_t *keys = stream + round * CALLS;
        uint64_t expected = 0, sum = 0, removed = 0;
        for (unsigned i = 0; i < CALLS; ++i) {
            unsigned j = next_random() % (i + 1);
            shuffled[i] = shuffled[j];
            shuffled[j] = keys[i % SLOTS];
            if (i % SLOTS < LIVE) expected += 1ULL + ~keys[i % SLOTS];
        }
        int64_t start = now_ns();
        for (unsigned i = 0; i < CALLS; ++i) {
            uint32_t value = 0;
            if (Lookup(table, &tags, &entries, shuffled[i], &value)) sum += 1ULL + value;
        }
        long long lookup = now_ns() - start;
        CHECK(sum == expected);
        int ok = 1;
        start = now_ns();
        for (unsigned i = 0; i < CALLS; ++i) {
            uint32_t incoming = keys[i + LIVE];
            ok &= Remove(table, &tags, &entries, &count, keys[i], &prior);
            ok &= Put(table, &tags, &entries, &count, incoming, ~incoming, &prior);
            removed += prior;
        }
        long long churn = now_ns() - start;
        for (unsigned i = 0; i < CALLS; ++i) removed -= ~keys[i];
        CHECK(ok && count == LIVE && !removed);
        if (round) printf("%d %d %lld %lld\n", LIVE, CALLS, lookup, churn);
    }
    for (unsigned i = TOTAL - LIVE; i < TOTAL; ++i) {
        CHECK(Lookup(table, &tags, &entries, stream[i], &prior) && prior == ~stream[i]);
    }
}

int main(void) {
    benchmark(8);
    benchmark(128);
    benchmark_u32();
    return 0;
}
#endif
