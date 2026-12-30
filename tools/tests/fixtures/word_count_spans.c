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

/* The caller owns both spans. Validate their input bytes before entering the counter.
   A refused input has no Update tag and cannot alter the table. */
static int count_input(WordTable *table, unsigned char *arena, Span *keys, Span *word, unsigned long split) {
    const unsigned char *bytes = arena + word->cursor;
    if (split > word->length) return 0;
    holdfast_utf8_summary left = holdfast_utf8_summarize(bytes, split);
    holdfast_utf8_summary right = holdfast_utf8_summarize(bytes + split, word->length - split);
    if (!holdfast_utf8_finish(holdfast_utf8_join(left, right))) return 0;
    return CountWord(arena, table, keys, word);
}

static int check_bad_inputs(void) {
    static const unsigned char words[][4] = {
        {0x80}, {0xc0, 0x80}, {0xe0, 0x9f, 0xbf}, {0xed, 0xa0, 0x80},
        {0xf0, 0x9f, 0x98}, {0xf4, 0x90, 0x80, 0x80}
    };
    static const unsigned long lengths[] = {1, 2, 3, 3, 3, 4};
    Span keys = {1, 1, 3, 1, 1, 1};
    WordTable table = {1, {0, 1, 1}, {0}};
    unsigned char arena[10] = {0, 'a'}, before[10], previous[sizeof table];
    memcpy(previous, &table, sizeof table);
    for (unsigned long i = 0; i < sizeof lengths / sizeof lengths[0]; ++i) {
        Span word = {5, 5, lengths[i], 1, 1, 0};
        memcpy(arena + 5, words[i], 4);
        memcpy(before, arena, sizeof arena);
        for (unsigned long split = 0; split <= lengths[i]; ++split) {
            if (count_input(&table, arena, &keys, &word, split) != 0 || copied ||
                memcmp(before, arena, sizeof arena) || memcmp(previous, &table, sizeof table) ||
                !span_matches(keys, 1, 3, 1) || !span_matches(word, 5, lengths[i], 0)) return 1;
        }
    }
    return 0;
}

static int check_word_update(WordTable *table, unsigned char *arena, const unsigned char *word, unsigned long word_length) {
    Span keys = {1, 1, 3, 1, 1, 1}, scratch = {5, 5, word_length, 1, 1, 0};
    unsigned char scratch_before[4];
    memset(arena + 5, 0xdd, 4);
    memcpy(arena + 5, word, word_length);
    memcpy(scratch_before, arena + 5, 4);
    copied = 0;
    int outcome = count_input(table, arena, &keys, &scratch, word_length / 2);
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
    if (check_bad_inputs()) return 1;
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
