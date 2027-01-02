/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct holdfast_span_byte Span;
typedef unsigned char byte;
enum { Capacity = 257, P = 1, V = Capacity + 2 };

#define CHECK(expr) do { if (!(expr)) { \
    fprintf(stderr, "line %d: %s\n", __LINE__, #expr); exit(1); \
} } while (0)

static Span priorities, values;
static byte arena[2 * Capacity + 3];
static unsigned long count, size;
/* The oracle counts pairs independently of their physical positions. */
static unsigned pairs[256][256], pending[256];

static void enqueue(byte priority, byte value) {
    byte expected[sizeof arena];
    memcpy(expected, arena, sizeof arena);
    int room = size < priorities.length;
    reads = writes = 0;
    CHECK(Enqueue(arena, &priorities, &values, &count, priority, value) == room);
    CHECK(!reads && writes == (room ? 2UL : 0UL));
    if (room) {
        expected[P + size] = priority;
        expected[V + size] = value;
        ++pairs[priority][value];
        ++pending[priority];
        ++size;
    }
    CHECK(count == size && !memcmp(arena, expected, sizeof arena));
}

static void take(void) {
    byte expected[sizeof arena], priority = 29, value = 41;
    memcpy(expected, arena, sizeof arena);
    unsigned min = 0;
    while (min < 256 && !pending[min]) ++min;
    CHECK((min < 256) == (size != 0));
    reads = writes = 0;
    CHECK(PeekMin(arena, &priorities, &values, count, &priority, &value) == (size != 0));
    CHECK(!writes && reads <= (size ? size + 2 : 0));
    CHECK(!memcmp(arena, expected, sizeof arena));
    if (size) {
        CHECK(priority == min && pairs[min][value] > 0);
        /* Resolve ties by the first live slot, even after an earlier gap was filled. */
        unsigned long slot = 0;
        while (slot < size && expected[P + slot] != min) ++slot;
        CHECK(slot < size && value == expected[V + slot]);
        expected[P + slot] = expected[P + size - 1];
        expected[V + slot] = expected[V + size - 1];
    } else {
        CHECK(priority == 29 && value == 41);
    }
    byte removed = 73, payload = 83;
    reads = writes = 0;
    CHECK(DequeueMin(arena, &priorities, &values, &count, &removed, &payload) == (size != 0));
    CHECK(writes == (size ? 2UL : 0UL) && reads <= (size ? size + 4 : 0));
    if (size) {
        CHECK(removed == priority && payload == value);
        --pending[min];
        --pairs[min][value];
        --size;
    } else {
        CHECK(removed == 73 && payload == 83);
    }
    CHECK(count == size && !memcmp(arena, expected, sizeof arena));
}

static void history(unsigned long capacity) {
    memset(arena, 0xa5, sizeof arena);
    priorities = (Span){P, P, capacity, 1, 1, 1};
    values = (Span){V, V, capacity, 1, 1, 1};
    take();
    for (unsigned long i = 0; i < capacity; ++i) enqueue((byte)(255 - i), (byte)(i * 7));
    enqueue(0, 42);
    for (unsigned long i = 0; i < 3 * capacity; ++i) {
        take();
        enqueue((byte)(i % 5), (byte)(i % 7));
    }
    while (size) take();
    take();
    /* The same pair can occur twice. Moving the last pair changes the tie order. */
    enqueue(0, 73);
    enqueue(255, 8);
    enqueue(255, 8);
    enqueue(255, 0);
    while (size) take();
}

int main(void) {
    for (unsigned long i = 0; i <= 16; ++i) history(i);
    history(Capacity);
    puts("priority queue histories passed");
    return 0;
}
