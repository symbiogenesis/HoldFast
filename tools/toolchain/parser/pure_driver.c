/* SPDX-License-Identifier: Apache-2.0 */
// Bounded I/O and storage for the [HoldFast parser](Pure.hf).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <limits.h>

_Static_assert(ULONG_MAX >= 0xffffffffffffffffUL, "use the LP64 lowering");

enum { MAX_BYTES = 65536, MAX_STACK = 2 * MAX_BYTES, MAX_OUTPUT = 8 * 1024 * 1024 };
enum { STACK = MAX_BYTES + 1, TABLE = STACK + MAX_STACK + 2, PAIR_BYTES = 3 * 256 };
enum { LIMIT = 7, ACCEPT = 35 };
enum { SYMBOL_BYTES = 7 * (MAX_BYTES + 1), OUTPUT = TABLE + SYMBOL_BYTES + 1 };
enum { SYMBOLS = OUTPUT + MAX_OUTPUT + 2 };
static unsigned char backing[SYMBOLS + SYMBOL_BYTES + 1];

unsigned long holdfast_outline(unsigned char *, struct holdfast_span_byte *,
                               struct holdfast_span_byte *, struct holdfast_span_byte *,
                               struct holdfast_span_byte *);
unsigned long holdfast_symbols(unsigned char *, struct holdfast_span_byte *,
                               struct holdfast_span_byte *, struct holdfast_span_byte *);
unsigned long holdfast_expressions(unsigned char *, struct holdfast_span_byte *,
                                   struct holdfast_span_byte *,
                                   struct holdfast_span_byte *, struct holdfast_span_byte *);
unsigned char holdfast_applications(unsigned char *, struct holdfast_span_byte *,
                                    struct holdfast_span_byte *, struct holdfast_span_byte *);
unsigned long holdfast_statements(unsigned char *, struct holdfast_span_byte *,
                                  struct holdfast_span_byte *, struct holdfast_span_byte *,
                                  struct holdfast_span_byte *);
unsigned long holdfast_types(unsigned char *, struct holdfast_span_byte *,
                             struct holdfast_span_byte *,
                             struct holdfast_span_byte *, struct holdfast_span_byte *,
                             struct holdfast_span_byte *);

int main(int argc, char **argv)
{
    size_t size = fread(backing, 1, MAX_BYTES + 1, stdin);
    if (ferror(stdin)) return 2;
    if (size > MAX_BYTES) return 3;
    int surface = argc == 2 && !strcmp(argv[1], "surface");
    size_t capacity = surface ? PAIR_BYTES : MAX_STACK;
    size_t output = MAX_OUTPUT;
    if (argc == 3 && (!strcmp(argv[1], "capacity") || !strcmp(argv[1], "output"))) {
        char *end;
        size_t n = strtoul(argv[2], &end, 10);
        if (end == argv[2] || *end) return 2;
        if (!strcmp(argv[1], "capacity")) capacity = n;
        else output = n;
        if (capacity > MAX_STACK || output > MAX_OUTPUT) return 2;
    } else if (argc != 1 && !surface) return 2;

    struct holdfast_span_byte input = {0, 0, size, 1, 1, 0};
    struct holdfast_span_byte stack = {STACK, STACK, capacity, 1, 1, 1};
    struct holdfast_span_byte dst = {OUTPUT, OUTPUT, output, 1, 1, 1};
    struct holdfast_Transcript result;
    backing[STACK - 1] = backing[STACK + capacity] = 255;
    backing[OUTPUT - 1] = backing[OUTPUT + output] = 255;
    if (surface) Surface(backing, &result, &input, &stack, &dst);
    else Parse(backing, &result, &input, &stack, &dst);
    if (backing[STACK - 1] != 255 || backing[STACK + capacity] != 255 ||
        backing[OUTPUT - 1] != 255 || backing[OUTPUT + output] != 255 ||
        result.Written > output) return 2;
    if (!result.Written) return result.Verdict == LIMIT ? 3 : 2;
    if (surface && result.Verdict == ACCEPT) {
        size_t offset = OUTPUT + result.Written;
        struct holdfast_span_byte tape = {OUTPUT, OUTPUT, result.Written, 1, 1, 0};
        struct holdfast_span_byte symbols = {SYMBOLS, SYMBOLS, SYMBOL_BYTES, 1, 1, 1};
        backing[SYMBOLS - 1] = backing[SYMBOLS + SYMBOL_BYTES] = 255;
        size_t count = holdfast_symbols(backing, &input, &tape, &symbols);
        if (!count || count > SYMBOL_BYTES || count % 7 ||
            backing[SYMBOLS - 1] != 255 || backing[SYMBOLS + SYMBOL_BYTES] != 255) return 2;
        struct holdfast_span_byte words = {SYMBOLS, SYMBOLS, count, 1, 1, 0};
        size_t slots = 7 * (size + 1);
        size_t base = OUTPUT - slots - 1;
        struct holdfast_span_byte table = {base, base, slots, 1, 1, 1};
        backing[base - 1] = 255;
        unsigned char decision = holdfast_applications(backing, &words, &stack, &table);
        if (backing[STACK - 1] != 255 || backing[STACK + capacity] != 255 ||
            backing[base - 1] != 255 || backing[OUTPUT - 1] != 255) return 2;
        if (decision == LIMIT) {
            if (output - result.Written < 7) return 3;
            memcpy(backing + offset, backing + base, 7);
            result.Written += 7;
            result.Verdict = LIMIT;
            goto publish;
        }
        if (decision != ACCEPT) return 2;
        struct holdfast_span_byte applications = {base, base, slots, 1, 1, 0};
        // Let the [outline pass](Declarations.hf#Start) read decisions by
        // source offset and tokens by transcript offset without copying.
        struct holdfast_span_byte indexed = {base, base, offset - base, 1, 1, 0};
        struct holdfast_span_byte outline = {offset, offset, output - result.Written, 1, 1, 1};
        size_t n = holdfast_outline(backing, &input, &indexed, &stack, &outline);
        if (backing[STACK - 1] != 255 || backing[STACK + capacity] != 255 ||
            backing[OUTPUT - 1] != 255 || backing[OUTPUT + output] != 255 ||
            n > output - result.Written || n % 7) return 2;
        if (!n) return 3;
        result.Written += n;
        result.Verdict = backing[offset + n - 7];
        if (result.Verdict == ACCEPT) {
            size_t start = offset + n;
            struct holdfast_span_byte expressions = {start, start, output - result.Written, 1, 1, 1};
            size_t k = holdfast_expressions(backing, &words, &applications, &stack, &expressions);
            if (backing[STACK - 1] != 255 || backing[STACK + capacity] != 255 ||
                backing[OUTPUT - 1] != 255 || backing[OUTPUT + output] != 255 ||
                k > output - result.Written || k % 7) return 2;
            if (!k) return 3;
            result.Written += k;
            result.Verdict = backing[start + k - 7];
            start += k;
            if (result.Verdict != ACCEPT) goto publish;
            struct holdfast_span_byte decls = {offset, offset, n, 1, 1, 0};
            struct holdfast_span_byte statements = {start, start, output - result.Written, 1, 1, 1};
            size_t r = holdfast_statements(backing, &words, &decls, &stack, &statements);
            if (backing[STACK - 1] != 255 || backing[STACK + capacity] != 255 ||
                backing[OUTPUT - 1] != 255 || backing[OUTPUT + output] != 255 ||
                r > output - result.Written || r % 7) return 2;
            if (!r) return 3;
            result.Written += r;
            result.Verdict = backing[start + r - 7];
            start += r;
            if (result.Verdict != ACCEPT) goto publish;
            struct holdfast_span_byte types = {start, start, output - result.Written, 1, 1, 1};
            size_t m = holdfast_types(backing, &words, &applications, &decls, &stack, &types);
            if (backing[STACK - 1] != 255 || backing[STACK + capacity] != 255 ||
                backing[OUTPUT - 1] != 255 || backing[OUTPUT + output] != 255 ||
                m > output - result.Written || m % 7) return 2;
            if (!m) return 3;
            result.Written += m;
            result.Verdict = backing[start + m - 7];
        }
    }
publish:
    if (fwrite(backing + OUTPUT, 1, result.Written, stdout) != result.Written ||
        fflush(stdout)) return 2;
    return result.Verdict == ACCEPT ? 0 : 1;
}
