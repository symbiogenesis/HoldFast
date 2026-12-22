/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
#include <stdint.h>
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

/* The span owns cap initialized bytes, even if fewer are logical entries.
   The two arrays provide disjoint 256-slot allocations and separate guards. */
static int relocate(byte *from, byte *to, index_t cap) {
    byte staging[256], saved[256];
    memcpy(saved, from, cap);
    memset(staging, 0x28, sizeof staging);
    memset(to, 9, 256);
    struct holdfast_slots_u8 src = holdfast_slots_u8_init((uintptr_t)from, 256, from, from);
    struct holdfast_slots_u8 dst = holdfast_slots_u8_init((uintptr_t)to, 256, to, staging);
    src.live_count = cap;
    CHECK(holdfast_slots_u8_disjoint(&src, &dst));
    if (cap) {
        CHECK(SaveAndMove(&src, &dst, cap) == saved[0]);
    } else {
        CHECK(MoveBacking(&src, &dst, cap));
    }
    CHECK(src.live_count == 0 && !src.has_rep_copy);
    CHECK(dst.live_count == cap && !dst.has_rep_copy);
    CHECK(!memcmp(saved, to, cap) && !memcmp(saved, staging, cap));
    for (index_t i = cap; i < 256; ++i) {
        CHECK(to[i] == 9 && staging[i] == 0x28);
    }
    byte replacement = cap ? (byte)(saved[0] ^ 0xff) : 73;
    CHECK(!holdfast_slots_u8_push(&src, replacement));
    CHECK(src.live_count == 1 && from[0] == replacement);
    for (index_t i = 0; i < cap; ++i) {
        CHECK(holdfast_slots_u8_read(&dst, i) == saved[i]);
    }
    return 0;
}

static int vector(index_t cap) {
    byte initial[258], moved[258], before[258], v = 73;
    byte *a = initial;
    memset(initial, 9, sizeof initial);
    memset(moved, 9, sizeof moved);
    Span s = storage(1, cap);
    index_t n = 0;
    for (index_t i = 0; i < cap; ++i) {
        PROBE(Append(a, &s, &n, (byte)i), 0, 1);
        CHECK(n == i + 1);
        PROBE(VectorAt(a, &s, n, i, &v), 1, 0);
        CHECK(v == i);
    }
    memcpy(before, a, sizeof before);
    PROBE(!Append(a, &s, &n, 0), 0, 0);
    CHECK(n == cap);
    CHECK(!relocate(initial + 1, moved + 1, cap));
    a = moved;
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
    CHECK(!memcmp(a, before, sizeof before) && a[0] == 9 && a[cap + 1] == 9);
    return 0;
}

static int fifo(index_t cap, index_t start) {
    byte initial[258], moved[258], before[258], v = 73;
    byte *a = initial;
    memset(initial, 9, sizeof initial);
    memset(moved, 9, sizeof moved);
    Span s = storage(1, cap);
    index_t h = start, n = 0;
    for (index_t i = 0; i < cap; ++i) {
        PROBE(Enqueue(a, &s, h, &n, (byte)i), 0, 1);
        CHECK(n == i + 1);
    }
    memcpy(before, a, sizeof before);
    PROBE(!Enqueue(a, &s, h, &n, 255), 0, 0);
    CHECK(n == cap && !memcmp(a, before, sizeof before));
    CHECK(!relocate(initial + 1, moved + 1, cap));
    a = moved;
    for (index_t i = 0; i < 2 * cap; ++i) {
        PROBE(Front(a, &s, h, n, &v), 1, 0);
        CHECK(v == (byte)i);
        PROBE(Dequeue(a, &s, &h, &n, &v), 1, 0);
        CHECK(v == (byte)i && h == (start + i + 1) % cap);
        if (i < cap) {
            CHECK(n + 1 == cap);
            PROBE(Enqueue(a, &s, h, &n, (byte)(i + cap)), 0, 1);
            CHECK(n == cap);
        } else if (i == cap) {
            CHECK(!relocate(moved + 1, initial + 1, cap));
            a = initial;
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

static int move_fifo(index_t cap, index_t start, index_t live, index_t room) {
    byte arena[516], before[516];
    Span src = storage(1, cap), dst = storage(258, room);
    index_t h = start, n = live, head = room ? room - 1 : 0, count = 0;
    memset(arena, 0xa7, sizeof arena);
    for (index_t i = 0; i < live; ++i) {
        arena[1 + (start + i) % cap] = (byte)(i * 37 + 9);
    }
    memcpy(before, arena, sizeof arena);
    reads = writes = copied = ranges = 0;
    CHECK(MoveFifo(arena, &src, &h, &n, &dst, &head, &count));
    CHECK(h == 0 && n == 0 && head == 0 && count == live);
    CHECK(intact(src, 1, cap) && intact(dst, 258, room));
    CHECK(!reads && !writes && copied == live && ranges <= 2);
    CHECK(!memcmp(arena, before, 258));
    CHECK(!memcmp(arena + 258 + live, before + 258 + live, sizeof arena - 258 - live));
    for (index_t i = 0; i < live; ++i) {
        CHECK(copy_from[i] == 1 + (start + i) % cap);
        CHECK(copy_to[i] == 258 + i);
    }
    memset(arena + 1, 0xc1, cap);
    for (index_t i = 0; i < live; ++i) {
        byte v = 0;
        CHECK(Dequeue(arena, &dst, &head, &count, &v));
        CHECK(v == (byte)(i * 37 + 9));
    }
    CHECK(!count);
    return 0;
}

static int counts(index_t cap) {
    byte table[515], expected[515];
    memset(table, 0x91, sizeof table);
    memcpy(expected, table, sizeof table);
    Span keys = storage(1, cap), counters = storage(258, cap);
    index_t n = 0;
    for (index_t i = 0; i < 256; ++i) {
        byte key = (byte)(i * 73 + 11);
        if (i < cap) {
            PROBE(Increment(table, &keys, &counters, &n, key) == HF_TAG_CountUpdate_Added, i, 2);
            expected[1 + i] = key;
            expected[258 + i] = 1;
            CHECK(n == i + 1);
        } else {
            PROBE(Increment(table, &keys, &counters, &n, key) == HF_TAG_CountUpdate_TableFull, cap, 0);
            CHECK(n == cap);
        }
        CHECK(!memcmp(table, expected, sizeof table));
    }
    for (index_t i = 0; i < cap; ++i) {
        byte key = expected[1 + i];
        /* Include a bound zero and both sides of the overflow boundary at every capacity. */
        for (index_t step = 0; step < 4; ++step) {
            byte value = (byte[]){0, (byte)i, 254, 255}[step];
            table[258 + i] = expected[258 + i] = value;
            if (value == 255) {
                PROBE(Increment(table, &keys, &counters, &n, key) == HF_TAG_CountUpdate_CountOverflow, i + 2, 0);
            } else {
                PROBE(Increment(table, &keys, &counters, &n, key) == HF_TAG_CountUpdate_Incremented, i + 2, 1);
                ++expected[258 + i];
            }
            CHECK(n == cap && !memcmp(table, expected, sizeof table));
        }
    }
    CHECK(intact(keys, 1, cap) && intact(counters, 258, cap));
    return 0;
}

static int bindings(index_t cap) {
    byte old_table[515], old_set[258], new_table[515], new_set[258];
    byte *table = old_table, *set = old_set;
    byte saved[515], members[258], present[256] = {0}, model[256] = {0};
    memset(old_table, 9, sizeof old_table);
    memset(old_set, 9, sizeof old_set);
    memset(new_table, 9, sizeof new_table);
    memset(new_set, 9, sizeof new_set);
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
    memcpy(members, set, sizeof members);
    for (index_t i = 0; i < 256; ++i) {
        byte k = (byte)(i * 73 + 11);
        prior = 97;
        if (present[k]) {
            PROBE(Put(table, &keys, &values, &n, k, (byte)(k ^ 170), &prior), i + 2, 1);
            CHECK(prior == model[k]);
            model[k] = (byte)(k ^ 170);
            PROBE(Insert(set, &items, &m, k), i + 1, 0);
        } else {
            memcpy(saved, table, sizeof saved);
            PROBE(!Put(table, &keys, &values, &n, k, k, &prior), cap, 0);
            PROBE(!Insert(set, &items, &m, k), cap, 0);
            CHECK(prior == 97 && !memcmp(saved, table, sizeof saved));
        }
        CHECK(n == cap && m == cap && !memcmp(set, members, sizeof members));
    }
    CHECK(!relocate(old_table + 1, new_table + 1, cap));
    CHECK(!relocate(old_table + 258, new_table + 258, cap));
    CHECK(!relocate(old_set + 1, new_set + 1, cap));
    table = new_table;
    set = new_set;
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
        if (vector(cap) || counts(cap) || bindings(cap)) return 1;
        for (index_t start = 0; start == 0 || start < cap; ++start) {
            for (index_t n = 0; n <= cap; ++n) {
                if (cap > 16 && n > 1 && n < cap - 1 &&
                    n != cap - start && n != cap - start + 1) continue;
                if (move_fifo(cap, start, n, cap) || move_fifo(cap, start, n, n)) return 1;
            }
            if (fifo(cap, start)) {
                fprintf(stderr, "FIFO capacity %lu, start %lu\n", cap, start);
                return 1;
            }
        }
    }
    puts("257 capacities, every ring head and every byte key");
    return 0;
}
