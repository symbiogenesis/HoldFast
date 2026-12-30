/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <threads.h>

static unsigned char reference_digest(
    unsigned char seed, const unsigned char *input, unsigned long length
) {
    unsigned int weighted = 0;
    unsigned int weight = 1;
    for (unsigned long i = length; i > 0; --i) {
        weighted = (weighted + input[i - 1] * weight) % 256U;
        weight = (weight * 31U) % 256U;
    }
    return (unsigned char)((seed * weight + weighted) % 256U);
}

static struct holdfast_span_byte span(unsigned long start, unsigned long length) {
    return (struct holdfast_span_byte) {
        .cursor = start, .base = start, .length = length, .tag = 1, .perm_read = 1, .perm_write = 0,
    };
}

struct summary {
    unsigned char weight, offset;
};

static struct summary combine(struct summary a, struct summary b) {
    struct summary result = {0};
    result.offset = Compose(a.weight, a.offset, b.weight, b.offset, &result.weight);
    return result;
}

/* Each subtree owns a contiguous chunk range [lo, hi). See the
   [ordered tree model](../../rocq/streaming_checksum.v). */
static void reduce(
    unsigned char *backing, const struct holdfast_span_byte *parts,
    unsigned lo, unsigned hi, struct summary *tree, unsigned node
) {
    struct summary *result = &tree[node];
    if (hi == lo) {
        *result = (struct summary){1, 0};
    } else if (hi - lo == 1) {
        struct holdfast_span_byte chunk = parts[lo];
        result->offset = Summarize(backing, &chunk, &result->weight);
    } else {
        unsigned mid = lo + (hi - lo) / 2;
        reduce(backing, parts, lo, mid, tree, 2 * node);
        reduce(backing, parts, mid, hi, tree, 2 * node + 1);
        *result = combine(tree[2 * node], tree[2 * node + 1]);
    }
}

static void scan(
    const struct summary *tree, unsigned node, unsigned lo, unsigned hi,
    unsigned char seed, unsigned *prefixes
) {
    if (lo == hi) return;
    if (hi - lo == 1) {
        prefixes[lo] = Advance(seed, tree[node].weight, tree[node].offset);
    } else {
        unsigned mid = lo + (hi - lo) / 2;
        struct summary a = tree[2 * node];
        unsigned char right = Advance(seed, a.weight, a.offset);
        scan(tree, 2 * node, lo, mid, seed, prefixes);
        scan(tree, 2 * node + 1, mid, hi, right, prefixes);
    }
}

enum { MAX_BYTES = 8, MAX_PARTS = 2 * MAX_BYTES + 1 };

static int check_partition(
    unsigned char *backing, const unsigned char *input, unsigned char seed,
    unsigned length, unsigned cuts, int include_empty, unsigned long *checked
) {
    struct holdfast_span_byte parts[MAX_PARTS];
    unsigned count = 0;
    for (unsigned start = 0, end = 1; end <= length; ++end) {
        if (end == length || (cuts & (1U << (end - 1)))) {
            if (include_empty) parts[count++] = span(1 + start, 0);
            parts[count++] = span(1 + start, end - start);
            start = end;
        }
    }
    if (include_empty) parts[count++] = span(1 + length, 0);

    /* A heap-indexed tree has fewer than four slots per leaf. */
    struct summary tree[4 * MAX_PARTS] = {0};
    unsigned prefixes[MAX_PARTS + 1];
    for (unsigned i = 0; i <= MAX_PARTS; ++i) prefixes[i] = 256;
    reduce(backing, parts, 0, count, tree, 1);
    scan(tree, 1, 0, count, seed, prefixes);
    if (Advance(seed, tree[1].weight, tree[1].offset) != reference_digest(seed, input, length))
        return 2;
    unsigned char state = seed;
    unsigned long consumed = 0;
    for (unsigned i = 0; i < count; ++i) {
        consumed += parts[i].length;
        state = Update(backing, state, &parts[i]);
        if (state != reference_digest(seed, input, consumed)) return 3;
        if (prefixes[i] != state) return 4;
        ++*checked;
    }
    if (consumed != length) return 5;
    for (unsigned i = count; i <= MAX_PARTS; ++i)
        if (prefixes[i] != 256) return 5;
    return 0;
}

enum {
    PARTS = 5, SPLIT = PARTS / 2, WIDTH = 64, TAIL = 19,
    PAYLOAD = (PARTS - 1) * WIDTH + TAIL
};
enum { PENDING, REDUCED, SCANNED };

struct branch {
    unsigned char *backing;
    const struct holdfast_span_byte *parts;
    struct summary *tree;
    unsigned (*prefixes)[PARTS + 1];
    unsigned node, lo, hi;
};

static int reduce_branch(void *arg) {
    const struct branch *b = arg;
    reduce(b->backing, b->parts, b->lo, b->hi, b->tree, b->node);
    return REDUCED;
}

static int scan_branch(void *arg) {
    const struct branch *b = arg;
    for (unsigned seed = 0; seed < 256; ++seed) {
        unsigned char start = (unsigned char)seed;
        if (b->lo) start = Advance(start, b->tree[2].weight, b->tree[2].offset);
        scan(b->tree, b->node, b->lo, b->hi, start, b->prefixes[seed]);
    }
    return SCANNED;
}

/* The worker and caller write disjoint subtrees during reduction, then
   disjoint columns of each prefix row. Join before reading either result. */
static int run_pair(thrd_start_t task, struct branch pair[2]) {
    thrd_t worker;
    if (thrd_create(&worker, task, &pair[1]) != thrd_success) return PENDING;
    int left = task(&pair[0]), right = PENDING;
    if (thrd_join(worker, &right) != thrd_success) abort();
    return left == right ? right : PENDING;
}

static int check_parallel(void) {
    unsigned char original[PAYLOAD], backing[PAYLOAD];
    for (unsigned i = 0; i < PAYLOAD; ++i) original[i] = (unsigned char)(37 * i + i / 5 + 11);
    memcpy(backing, original, sizeof(original));
    struct holdfast_span_byte parts[PARTS];
    for (unsigned i = 0; i < PARTS; ++i)
        parts[i] = span(i * WIDTH, i == PARTS - 1 ? TAIL : WIDTH);
    struct summary tree[4 * PARTS] = {0};
    unsigned prefixes[256][PARTS + 1];
    for (unsigned seed = 0; seed < 256; ++seed)
        for (unsigned i = 0; i <= PARTS; ++i) prefixes[seed][i] = 256;
    struct branch pair[] = {
        {backing, parts, tree, prefixes, 2, 0, SPLIT},
        {backing, parts, tree, prefixes, 3, SPLIT, PARTS},
    };
    if (run_pair(reduce_branch, pair) != REDUCED) return 7;
    tree[1] = combine(tree[2], tree[3]);
    if (run_pair(scan_branch, pair) != SCANNED) return 8;

    unsigned checked = 0;
    for (unsigned seed = 0; seed < 256; ++seed) {
        unsigned mid = SPLIT * WIDTH;
        if (Advance(seed, tree[2].weight, tree[2].offset) != reference_digest(seed, original, mid) ||
            Advance(seed, tree[3].weight, tree[3].offset) != reference_digest(seed, original + mid, PAYLOAD - mid) ||
            Advance(seed, tree[1].weight, tree[1].offset) != reference_digest(seed, original, PAYLOAD)) return 9;
        for (unsigned i = 0; i < PARTS; ++i) {
            unsigned end = i == PARTS - 1 ? PAYLOAD : (i + 1) * WIDTH;
            if (prefixes[seed][i] != reference_digest(seed, original, end)) return 10;
            ++checked;
        }
        if (prefixes[seed][PARTS] != 256) return 11;
    }
    if (memcmp(backing, original, sizeof(original)) != 0) return 12;
    printf("%u parallel prefixes\n", checked);
    return 0;
}

int main(void) {
    const unsigned char original[] = {91, 0, 255, 3, 253, 6, 6, 42, 1, 99};
    _Static_assert(sizeof(original) == MAX_BYTES + 2, "payload and two guards");
    unsigned char backing[sizeof(original)];
    memcpy(backing, original, sizeof(original));
    unsigned long trials = 0, checked = 0;

    for (unsigned int seed = 0; seed < 256U; ++seed) {
        for (unsigned length = 0; length <= MAX_BYTES; ++length) {
            unsigned char initial = (unsigned char)seed;
            unsigned char expected = reference_digest(initial, original + 1, length);
            struct holdfast_span_byte whole = span(1, length);
            if (Update(backing, initial, &whole) != expected) {
                return 1;
            }
            unsigned partitions = length == 0 ? 1 : 1U << (length - 1);
            for (unsigned cuts = 0; cuts < partitions; ++cuts) {
                for (int empty = 0; empty <= 1; ++empty) {
                    int result = check_partition(backing, original + 1, initial, length, cuts, empty, &checked);
                    if (result) return result;
                }
                ++trials;
            }
        }
    }

    if (memcmp(backing, original, sizeof(original)) != 0) {
        return 6;
    }
    printf("%lu partitions, %lu prefixes\n", trials, checked);
    return check_parallel();
}
