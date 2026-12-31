/* SPDX-License-Identifier: Apache-2.0 */
// Bounded host for the [predictive grammar](Pure.hf). The generated
// definitions precede this adapter in one translation unit.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <limits.h>

_Static_assert(ULONG_MAX >= 0xffffffffffffffffUL, "use the LP64 lowering");

enum { MAX_BYTES = 65536, MAX_STACK = 2 * MAX_BYTES };
enum { LIMIT = 7, SHIFT = 32, ACCEPT = 35, MARK = 192 };

static unsigned char source[MAX_BYTES + 1];
static unsigned char pending[MAX_STACK + 2];

enum { PAIR_BYTES = 3 * 256, SYNTAX = 6 };

static int pairs(size_t size)
{
    struct holdfast_span_byte input = {0, 0, size, 1, 1, 0};
    struct holdfast_span_byte slots = {1, 1, PAIR_BYTES, 1, 1, 1};
    struct holdfast_Window window = {0};
    pending[0] = pending[PAIR_BYTES + 1] = 255;
    for (;;) {
        struct holdfast_PairEvent event;
        if (window.Cursor == size) {
            EndWindow(&event, &window);
        } else {
            size_t quotes = 0;
            struct holdfast_Probe step;
            unsigned char top = Expected(pending, &slots, window.Depth);
            while (CountQuote(source, &input, &window, quotes)) ++quotes;
            ProbeAt(source, &step, &input, &window, quotes, top);
            IndexPair(pending, &event, &slots, &window, &step, top, size);
            if (pending[0] != 255 || pending[PAIR_BYTES + 1] != 255) return 2;
        }
        window = event.Next;
        if (!event.Role) continue;
        printf("%u %lu %lu\n", (unsigned)event.Role, event.Start, event.Stop);
        if (event.Role == ACCEPT) return 0;
        if (event.Role == LIMIT || event.Role == SYNTAX) return 1;
    }
}

int main(int argc, char **argv)
{
    size_t size = fread(source, 1, MAX_BYTES + 1, stdin);
    if (ferror(stdin)) return 2;
    if (size > MAX_BYTES) { printf("%u 0 0\n", (unsigned)LIMIT); return 1; }
    if (argc == 2 && !strcmp(argv[1], "pairs")) return pairs(size);
    size_t capacity = MAX_STACK;
    if (argc == 3 && !strcmp(argv[1], "capacity")) {
        char *end;
        capacity = strtoul(argv[2], &end, 10);
        if (end == argv[2] || *end || capacity > MAX_STACK) return 2;
    } else if (argc != 1) return 2;
    struct holdfast_span_byte input = {0, 0, size, 1, 1, 0};
    struct holdfast_span_byte stack = {1, 1, capacity, 1, 1, 1};
    struct holdfast_ParseState state;
    pending[0] = pending[capacity + 1] = 255;
    Initialize(pending, &state, &stack, size);
    for (;;) {
        while (NeedsInput(&state)) {
            struct holdfast_ParseState next;
            ReadInput(source, &next, &input, &state);
            state = next;
        }
        struct holdfast_Frame frame;
        struct holdfast_Event event;
        AdvanceFrame(pending, &frame, &stack, &state);
        if (pending[0] != 255 || pending[capacity + 1] != 255) return 2;
        Emit(&event, &state, &frame, size, capacity);
        state = event.Next;
        if (!event.Code) continue;
        printf("%u %lu %lu", (unsigned)event.Code, event.Start, event.Stop);
        if (event.Code >= MARK) {
            struct holdfast_Production p = event.Layout;
            printf(" %u %u %u %u %u %u %u %u", (unsigned)p.A, (unsigned)p.B, (unsigned)p.C,
                   (unsigned)p.D, (unsigned)p.E, (unsigned)p.F, (unsigned)p.G, (unsigned)p.H);
        }
        putchar('\n');
        if (event.Code == ACCEPT) return 0;
        if (event.Code != SHIFT && event.Code < MARK) return 1;
    }
}
