/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
#include <string.h>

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
        struct summary a = tree[2 * node], b = tree[2 * node + 1];
        result->offset = Compose(a.weight, a.offset, b.weight, b.offset, &result->weight);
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
    return 0;
}
