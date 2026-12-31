/* SPDX-License-Identifier: Apache-2.0 */
// Bounded host for the [predictive grammar](Pure.hf). The generated
// definitions precede this adapter in one translation unit.
#include <stdio.h>
#include <limits.h>

_Static_assert(ULONG_MAX >= 0xffffffffffffffffUL, "use the LP64 lowering");

enum { MAX_BYTES = 65536, MAX_STACK = 2 * MAX_BYTES, MAX_DEPTH = 256 };
enum { END = 1, SPACE = 4, UNSUPPORTED = 5, LIMIT = 7, FILE_ENTRY = 128 };
enum { SHIFT = 32, PREDICT = 33, REDUCE = 34, ACCEPT = 35, PRIOR_TYPE = 36 };

typedef struct {
    unsigned char tag;
    size_t start, stop;
} token;

static unsigned char source[MAX_BYTES + 3];
static unsigned char pending[MAX_STACK];

static token scan(size_t start, size_t size)
{
    size_t cursor = start;
    struct holdfast_Step step = {0};
    for (;;) {
        Scan(&step, step.Mode, source[cursor], source[cursor + 1], source[cursor + 2],
             cursor - start, step.Value);
        cursor += step.Advance;
        if (cursor > size || (step.Output == 0 && !step.Advance)) {
            return (token){ LIMIT, start, start };
        }
        if (step.Output == SPACE) {
            if (cursor == start) return (token){ LIMIT, start, start };
            start = cursor;
        } else if (step.Output) {
            return (token){ step.Output, start, cursor };
        }
    }
}

static int reject(unsigned int kind, size_t offset)
{
    printf("%u %zu %zu\n", kind, offset, offset);
    return 1;
}


enum { PLAIN = 0, LINE = 1, NESTED = 2, RAW = 4, IGNORE = 0, OTHER = 1, CLOSING = 2,
       LAMBDA = 3, PROBE = 4, SYNTAX = 6, HOLE_END = 126 };

static int pairs(size_t size)
{
    struct holdfast_Probe step = {0};
    size_t opens[MAX_DEPTH], height = 0, holes = 0, comment = 0;
    unsigned char expected[MAX_DEPTH];
    size_t open = 0, close = 0;
    for (size_t i = 0; i < size; i += step.Advance) {
        size_t quotes = 0;
        if (step.Mode == PLAIN || step.Mode == RAW) {
            while (source[i + quotes] == '"') ++quotes;
        }
        unsigned char top = height ? expected[height - 1] : 0;
        unsigned char previous = step.Mode;
        Lookahead(&step, step.Mode, step.Count, source[i], source[i + 1],
                  source[i + 2], source[i + 3], quotes, top, holes != 0);
        if (step.Mode == NESTED && previous != NESTED) comment = i;
        if (step.Action == LIMIT) return reject(LIMIT, height ? opens[0] : i);
        if (step.Action == SYNTAX) return reject(SYNTAX, i);
        if (!step.Advance || step.Advance > size - i) return 2;
        if (step.Action == IGNORE) continue;
        if (close) {
            unsigned int role = step.Action == LAMBDA || step.Action == PROBE ? step.Action : OTHER;
            printf("%u %zu %zu\n", role, open, close);
            close = 0;
        }
        if (step.Action == CLOSING) {
            if (!height) return 2;
            --height;
            if (top == HOLE_END) --holes;
            if (top == ')') {
                open = opens[height];
                close = i + 1;
            }
        } else if (step.Action > LIMIT) {
            if (height == MAX_DEPTH) return reject(LIMIT, opens[0]);
            expected[height] = step.Action;
            opens[height++] = i;
            if (step.Action == HOLE_END) ++holes;
        }
    }
    if (step.Mode == NESTED) return reject(SYNTAX, comment);
    if (height || (step.Mode != PLAIN && step.Mode != LINE)) return reject(SYNTAX, size);
    if (close) printf("%u %zu %zu\n", (unsigned)OTHER, open, close);
    printf("%u %zu %zu\n", (unsigned)ACCEPT, size, size);
    return 0;
}

int main(int argc, char **argv)
{
    size_t size = fread(source, 1, MAX_BYTES + 1, stdin);
    if (ferror(stdin)) return 2;
    if (size > MAX_BYTES) return reject(LIMIT, 0);
    if (argc == 2 && argv[1][0] == 'p') return pairs(size);
    size_t depth = 0, height = 1;
    pending[0] = FILE_ENTRY;
    token prior = {0}, current = scan(0, size), following = scan(current.stop, size);
    // A bound on both consumption and expansion, including epsilon rules.
    for (size_t fuel = 64 * (size + 1); fuel && height; --fuel) {
        unsigned char top = pending[--height];
        unsigned char action = Dispatch(top, prior.tag, current.tag, following.tag);
        switch (action) {
            case PREDICT: {
                struct holdfast_Production p;
                Expand(&p, top, current.tag, following.tag);
                unsigned char rhs[] = {p.A, p.B, p.C, p.D, p.E, p.F, p.G, p.H};
                for (size_t i = sizeof rhs; i; --i) {
                    if (!rhs[i - 1]) continue;
                    if (height == MAX_STACK) return reject(LIMIT, current.start);
                    pending[height++] = rhs[i - 1];
                }
                break;
            }
            case REDUCE:
                printf("%u %zu %zu\n", (unsigned)top, current.start, prior.stop);
                break;
            case SHIFT:
                depth = Nesting(depth, current.tag);
                if (depth > MAX_DEPTH) return reject(LIMIT, current.start);
                printf("%u %zu %zu\n", (unsigned)SHIFT, current.start, current.stop);
                prior = current;
                current = following;
                following = scan(current.stop, size);
                break;
            case ACCEPT:
                if (height || current.tag != END || current.start != size) return 2;
                printf("%u %zu %zu\n", (unsigned)ACCEPT, size, size);
                return 0;
            case PRIOR_TYPE:
                return reject(UNSUPPORTED, prior.start);
            default:
                return reject(action, current.start);
        }
    }
    return reject(LIMIT, current.start);
}
