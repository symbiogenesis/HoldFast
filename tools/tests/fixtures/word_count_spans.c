/* SPDX-License-Identifier: Apache-2.0 */
#include <limits.h>
#include <stdio.h>
#include <string.h>

typedef struct holdfast_span_byte Span;
typedef struct holdfast_WordTable WordTable;

static int intact(Span s, unsigned long start, unsigned long length, int writable) {
    return s.cursor == start && s.base == start && s.length == length &&
           s.tag && s.perm_read && s.perm_write == writable;
}

static int probe(WordTable *table, unsigned char *arena, const unsigned char *word, unsigned long size) {
    Span keys = {1, 1, 3, 1, 1, 1}, scratch = {5, 5, size, 1, 1, 0};
    unsigned char before[4];
    memset(arena + 5, 0xdd, 4);
    memcpy(arena + 5, word, size);
    memcpy(before, arena + 5, 4);
    copied = 0;
    int outcome = CountWord(arena, table, &keys, &scratch);
    if (memcmp(arena + 5, before, 4) || arena[0] != 0xee || arena[4] != 0xee || arena[9] != 0xee ||
        !intact(keys, 1, 3, 1) || !intact(scratch, 5, size, 0)) return 1;
    memset(arena + 5, 0xbb, 4);
    printf("%d %lu %lu %u %u %u %lu %lu %lu %lu %lu %lu\n",
           outcome, copied, table->Written, arena[1], arena[2], arena[3],
           table->First.Offset, table->First.Length, table->First.Count,
           table->Second.Offset, table->Second.Length, table->Second.Count);
    return 0;
}

int main(void) {
    unsigned char arena[10];
    for (unsigned long path = 0; path < WORDS * WORDS * WORDS * WORDS; ++path) {
        WordTable table = {0};
        unsigned long code = path;
        memset(arena, 0xee, sizeof arena);
        for (int step = 0; step < 4; ++step) {
            unsigned long key = code % WORDS;
            if (probe(&table, arena, words[key], sizes[key])) return 1;
            code /= WORDS;
        }
    }
    memset(arena, 0xee, sizeof arena);
    memcpy(arena + 1, "abc", 3);
    WordTable full = {3, {0, 2, ULONG_MAX}, {2, 1, ULONG_MAX}};
    if (probe(&full, arena, (const unsigned char *)"ab", 2)) return 1;
    return probe(&full, arena, (const unsigned char *)"c", 1);
}
