/* SPDX-License-Identifier: Apache-2.0 */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(expr) do { if (!(expr)) { \
    fprintf(stderr, "line %d: %s\n", __LINE__, #expr); exit(1); \
} } while (0)

enum { Capacity = 513 };
static struct holdfast_span_byte tree;
static unsigned char arena[4 * Capacity + 5];
static uint32_t frequencies[Capacity], total;
static unsigned long bins, levels;

static void reset(unsigned long size, unsigned extra) {
    extent = 4 * size + extra;
    bins = size;
    levels = 0;
    for (unsigned long n = size; n; n >>= 1) ++levels;
    memset(frequencies, 0, sizeof frequencies);
    total = 0;
    memset(arena, 0xa5, sizeof arena);
    tree = (struct holdfast_span_byte){1, 1, extent, 1, 1, 1};
    Clear(arena, &tree);
    for (unsigned long i = 0; i < sizeof arena; ++i)
        CHECK(arena[i] == (0 < i && i <= extent ? 0 : 0xa5));
}

static void update(unsigned long bin, uint32_t amount, int add) {
    unsigned char before[sizeof arena];
    memcpy(before, arena, sizeof arena);
    int ok = bin < bins && amount <= (add ? UINT32_MAX - total : frequencies[bin]);
    reads = writes = 0;
    int actual = add ? Add(arena, &tree, bin, amount) : Remove(arena, &tree, bin, amount);
    CHECK(actual == ok);
    CHECK(writes <= 4 * levels && reads <= (add ? 8 : 12) * levels);
    CHECK(tree.cursor == 1 && tree.base == 1 && tree.length == extent);
    CHECK(tree.tag && tree.perm_read && tree.perm_write);
    if (!ok) {
        CHECK(!writes && !memcmp(before, arena, sizeof arena));
        return;
    }
    if (add) {
        total += amount;
        frequencies[bin] += amount;
    } else {
        total -= amount;
        frequencies[bin] -= amount;
    }
    /* Reconstruct every block directly from the flat counts, including untouched nodes. */
    for (unsigned long end = 1; end <= bins; ++end) {
        unsigned long width = 1;
        while (end % (width * 2) == 0) width *= 2;
        uint32_t sum = 0;
        for (unsigned long i = end - width; i < end; ++i) sum += frequencies[i];
        for (unsigned b = 0; b < 4; ++b)
            before[1 + 4 * (end - 1) + b] = (unsigned char)(sum >> (8 * b));
    }
    CHECK(!memcmp(before, arena, sizeof arena));
}

static void select_order(uint32_t order) {
    unsigned long bin = ULONG_MAX;
    unsigned long expected = 0;
    uint32_t remaining = order;
    while (expected < bins && frequencies[expected] <= remaining)
        remaining -= frequencies[expected++];
    reads = writes = 0;
    CHECK(SelectByRank(arena, &tree, order, &bin) == (expected < bins));
    CHECK(bin == (expected < bins ? expected : ULONG_MAX));
    CHECK(!writes && reads <= 4 * levels);
}

static void check_queries(void) {
    uint32_t sum = 0;
    for (unsigned long i = 0; i <= bins; ++i) {
        reads = writes = 0;
        CHECK(PrefixSum(arena, &tree, i) == sum);
        CHECK(!writes && reads <= 4 * levels);
        reads = 0;
        CHECK(RangeSum(arena, &tree, i, ULONG_MAX) == total - sum);
        CHECK(!writes && reads <= 8 * levels);
        CHECK(RangeSum(arena, &tree, i, i) == 0 && RangeSum(arena, &tree, i, 0) == 0);
        if (i < bins) {
            CHECK(RangeSum(arena, &tree, i, i + 1) == frequencies[i]);
            if (frequencies[i]) {
                select_order(sum);
                select_order(sum + frequencies[i] - 1);
            }
            sum += frequencies[i];
        }
    }
    CHECK(sum == total && PrefixSum(arena, &tree, ULONG_MAX) == total);
    select_order(0);
    select_order(total / 2);
    select_order(total);
    select_order(UINT32_MAX);
}

static void store(unsigned long bin, uint32_t value) {
    for (unsigned b = 0; b < 4; ++b)
        arena[1 + 4 * bin + b] = (unsigned char)(value >> (8 * b));
}

static void round_trip(void) {
    unsigned char indexed[sizeof arena];
    memcpy(indexed, arena, sizeof arena);
    reads = writes = 0;
    Restore(arena, &tree);
    CHECK(reads <= 8 * bins && writes <= 4 * bins);
    for (unsigned long i = 0; i < bins; ++i)
        for (unsigned b = 0; b < 4; ++b)
            CHECK(arena[1 + 4 * i + b] == (unsigned char)(frequencies[i] >> (8 * b)));
    reads = writes = 0;
    CHECK(Build(arena, &tree));
    CHECK(reads <= 12 * bins && writes <= 4 * bins);
    CHECK(!memcmp(indexed, arena, sizeof arena));
}

static void history(unsigned long size, unsigned extra) {
    reset(size, extra);
    if (size >= 2) {
        unsigned char before[sizeof arena];
        store(0, UINT32_MAX);
        store(size - 1, 1);
        memcpy(before, arena, sizeof arena);
        reads = writes = 0;
        CHECK(!Build(arena, &tree));
        CHECK(!writes && !memcmp(before, arena, sizeof arena));
        reset(size, extra);
    }
    check_queries();
    round_trip();
    update(ULONG_MAX, 1, 1);
    update(size, 0, 0);
    update(0, 0, 1);
    update(0, UINT32_MAX, 1);
    if (size) {
        update(size - 1, 1, 1);
        update(size - 1, 0, 1);
        check_queries();
        round_trip();
        update(0, UINT32_MAX, 0);
        update(size - 1, 0x12345678, 1);
        update(0, 0xedcba987, 1);
        update(size / 2, UINT32_MAX, 0);
        check_queries();
        round_trip();
    }
    reset(size, extra);
    for (unsigned long i = 4 * bins; i < extent; ++i) arena[1 + i] = 0x5a;
    uint32_t state = 1;
    for (unsigned i = 0; i < 512; ++i) {
        state = state * 1664525u + 1013904223u;
        unsigned long bin = state % (size + 1);
        update(bin, state >> 20, state & 0x10000);
        select_order(total ? state % total : 0);
        if (i % 64 == 63) {
            check_queries();
            round_trip();
        }
    }
}

int main(void) {
    for (unsigned i = 0; i <= 32; ++i) history(i, i % 4);
    for (unsigned i = 64; i < Capacity; i *= 2) {
        history(i - 1, 0);
        history(i, 2);
        history(i + 1, 3);
    }
    puts("rank histories passed");
    return 0;
}
