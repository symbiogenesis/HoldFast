/* SPDX-License-Identifier: Apache-2.0 */
#include <limits.h>
#include <stdio.h>
#include <string.h>

typedef struct holdfast_span_byte Span;
typedef struct holdfast_WordTable WordTable;

static int span_matches(Span span, unsigned long start, unsigned long length, int writable) {
    return span.cursor == start && span.base == start && span.length == length &&
           span.tag && span.perm_read && span.perm_write == writable;
}

static int check_word_update(WordTable *table, unsigned char *arena, const unsigned char *word, unsigned long word_length) {
    Span keys = {1, 1, 3, 1, 1, 1}, scratch = {5, 5, word_length, 1, 1, 0};
    unsigned char scratch_before[4];
    memset(arena + 5, 0xdd, 4);
    memcpy(arena + 5, word, word_length);
    memcpy(scratch_before, arena + 5, 4);
    copied = 0;
    int outcome = CountWord(arena, table, &keys, &scratch);
    if (memcmp(arena + 5, scratch_before, 4) || arena[0] != 0xee || arena[4] != 0xee || arena[9] != 0xee ||
        !span_matches(keys, 1, 3, 1) || !span_matches(scratch, 5, word_length, 0)) return 1;
    memset(arena + 5, 0xbb, 4);
    printf("%d %lu %lu %u %u %u %lu %lu %lu %lu %lu %lu\n",
           outcome, copied, table->Written, arena[1], arena[2], arena[3],
           table->First.Offset, table->First.Length, table->First.Count,
           table->Second.Offset, table->Second.Length, table->Second.Count);
    return 0;
}

int main(void) {
    unsigned char arena[10];
    for (unsigned long sequence = 0; sequence < WORDS * WORDS * WORDS * WORDS; ++sequence) {
        WordTable table = {0};
        unsigned long remaining_words = sequence;
        memset(arena, 0xee, sizeof arena);
        for (int step = 0; step < 4; ++step) {
            unsigned long word_index = remaining_words % WORDS;
            if (check_word_update(&table, arena, words[word_index], sizes[word_index])) return 1;
            remaining_words /= WORDS;
        }
    }
    memset(arena, 0xee, sizeof arena);
    memcpy(arena + 1, "abc", 3);
    WordTable full_table = {3, {0, 2, ULONG_MAX}, {2, 1, ULONG_MAX}};
    if (check_word_update(&full_table, arena, (const unsigned char *)"ab", 2)) return 1;
    return check_word_update(&full_table, arena, (const unsigned char *)"c", 1);
}
