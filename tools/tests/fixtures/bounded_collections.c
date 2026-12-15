/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
#include <string.h>

typedef unsigned char byte;
typedef unsigned long index_t;
typedef struct holdfast_span_byte Span;

static Span storage(index_t offset, index_t capacity) {
    return (Span){
        .cursor = offset, .base = offset, .length = capacity,
        .tag = 1, .perm_read = 1, .perm_write = 1,
    };
}

static int intact(Span s, index_t offset, index_t n) {
    return s.cursor == offset && s.base == offset && s.length == n &&
           s.tag == 1 && s.perm_read == 1 && s.perm_write == 1;
}

#define CHECK(condition) do { if (!(condition)) { \
    fprintf(stderr, "line %d: %s\n", __LINE__, #condition); return 1; \
} } while (0)

#define PROBE(condition, expected_reads, expected_writes) do { \
    reads = writes = 0; \
    CHECK(condition); \
    CHECK(reads == (expected_reads) && writes == (expected_writes)); \
} while (0)

static int vector(index_t cap) {
    byte a[258], before[258], v = 73;
    memset(a, 9, sizeof a);
    Span s = storage(1, cap);
    index_t n = 0;
    for (index_t i = 0; i < cap; ++i) {
        PROBE(Append(a, &s, &n, (byte)i), 0, 1);
        CHECK(n == i + 1);
        PROBE(VectorAt(a, &s, n, i, &v), 1, 0);
        CHECK(v == i);
    }
    memcpy(before, a, sizeof a);
    PROBE(!Append(a, &s, &n, 0), 0, 0);
    CHECK(n == cap);
    v = 73;
    PROBE(!VectorAt(a, &s, n, n, &v), 0, 0);
    CHECK(v == 73);
    for (index_t i = cap; i; --i) {
        PROBE(Pop(a, &s, &n, &v), 1, 0);
        CHECK(n == i - 1 && v == n);
    }
    v = 73;
    PROBE(!Pop(a, &s, &n, &v), 0, 0);
    CHECK(n == 0 && v == 73 && intact(s, 1, cap));
    CHECK(!memcmp(a, before, sizeof a) && a[0] == 9 && a[cap + 1] == 9);
    return 0;
}

static int fifo(index_t cap, index_t start) {
    byte a[258], before[258], v = 73;
    memset(a, 9, sizeof a);
    Span s = storage(1, cap);
    index_t h = start, n = 0;
    for (index_t i = 0; i < cap; ++i) {
        PROBE(Enqueue(a, &s, h, &n, (byte)i), 0, 1);
        CHECK(n == i + 1);
    }
    memcpy(before, a, sizeof a);
    PROBE(!Enqueue(a, &s, h, &n, 255), 0, 0);
    CHECK(n == cap && !memcmp(a, before, sizeof a));
    for (index_t i = 0; i < 2 * cap; ++i) {
        PROBE(Front(a, &s, h, n, &v), 1, 0);
        CHECK(v == (byte)i);
        PROBE(Dequeue(a, &s, &h, &n, &v), 1, 0);
        CHECK(v == (byte)i && h == (start + i + 1) % cap);
        if (i < cap) {
            CHECK(n + 1 == cap);
            PROBE(Enqueue(a, &s, h, &n, (byte)(i + cap)), 0, 1);
            CHECK(n == cap);
        }
    }
    v = 73;
    PROBE(!Front(a, &s, h, n, &v), 0, 0);
    CHECK(v == 73);
    PROBE(!Dequeue(a, &s, &h, &n, &v), 0, 0);
    CHECK(v == 73 && n == 0 && h == start);
    CHECK(intact(s, 1, cap) && a[0] == 9 && a[cap + 1] == 9);
    return 0;
}

static int bindings(index_t cap) {
    byte table[515], set[258], saved[515], members[258], present[256] = {0}, model[256] = {0};
    memset(table, 9, sizeof table);
    memset(set, 9, sizeof set);
    Span keys = storage(1, cap), values = storage(258, cap), items = storage(1, cap);
    index_t n = 0, m = 0;
    byte prior = 97;
    for (index_t i = 0; i < cap; ++i) {
        byte k = (byte)(i * 73 + 11);
        present[k] = 1;
        model[k] = (byte)(k ^ 85);
        PROBE(Put(table, &keys, &values, &n, k, model[k], &prior), i, 2);
        PROBE(Insert(set, &items, &m, k), i, 1);
        CHECK(n == i + 1 && m == n && prior == 97);
    }
    memcpy(members, set, sizeof set);
    for (index_t i = 0; i < 256; ++i) {
        byte k = (byte)(i * 73 + 11);
        prior = 97;
        if (present[k]) {
            PROBE(Put(table, &keys, &values, &n, k, (byte)(k ^ 170), &prior), i + 2, 1);
            CHECK(prior == model[k]);
            model[k] = (byte)(k ^ 170);
            PROBE(Insert(set, &items, &m, k), i + 1, 0);
        } else {
            memcpy(saved, table, sizeof table);
            PROBE(!Put(table, &keys, &values, &n, k, k, &prior), cap, 0);
            PROBE(!Insert(set, &items, &m, k), cap, 0);
            CHECK(prior == 97 && !memcmp(saved, table, sizeof table));
        }
        CHECK(n == cap && m == cap && !memcmp(set, members, sizeof set));
    }
    for (index_t i = 0; i < 256; ++i) {
        byte k = (byte)(i * 113);
        byte found = 97;
        prior = 97;
        index_t pos = 0;
        while (pos < n && table[1 + pos] != k) ++pos;
        PROBE(Position(table, &keys, n, k) == pos, pos + present[k], 0);
        index_t seen = pos + present[k];
        PROBE(Lookup(table, &keys, &values, n, k, &found) == present[k], seen + present[k], 0);
        CHECK(found == (present[k] ? model[k] : 97));
        PROBE(Contains(set, &items, m, k) == present[k], seen, 0);
        PROBE(Remove(table, &keys, &values, &n, k, &prior) == present[k], seen + 3 * present[k], 2u * present[k]);
        PROBE(Erase(set, &items, &m, k) == present[k], seen + present[k], (index_t)present[k]);
        CHECK(prior == found && n == m && !memcmp(table + 1, set + 1, m));
        present[k] = 0;
        CHECK(!Contains(set, &items, m, k) && !Lookup(table, &keys, &values, n, k, &found));
        for (index_t j = 0; j < n; ++j) {
            CHECK(present[table[j + 1]] && table[j + 258] == model[table[j + 1]]);
        }
    }
    CHECK(n == 0 && intact(keys, 1, cap) && intact(items, 1, cap) && intact(values, 258, cap));
    CHECK(table[0] == 9 && table[cap + 1] == 9 && table[257] == 9 && table[cap + 258] == 9);
    CHECK(set[0] == 9 && set[cap + 1] == 9);
    return 0;
}

int main(void) {
    for (index_t cap = 0; cap <= 256; ++cap) {
        if (vector(cap) || bindings(cap)) return 1;
        for (index_t start = 0; start == 0 || start < cap; ++start) {
            if (fifo(cap, start)) {
                fprintf(stderr, "FIFO capacity %lu, start %lu\n", cap, start);
                return 1;
            }
        }
    }
    puts("257 capacities, every ring head and every byte key");
    return 0;
}
