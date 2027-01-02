/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
#include <string.h>

#define CHECK(condition) do { if (!(condition)) { \
    fprintf(stderr, "line %d, capacity %lu, start %lu: %s\n", __LINE__, cap, start, #condition); \
    return 1; \
} } while (0)

static int exercise(unsigned long cap, unsigned long start) {
    struct holdfast_span_byte items = {
        .cursor = 1, .base = 1, .length = cap, .tag = 1, .perm_read = 1, .perm_write = 1,
    };
    unsigned char bytes[258], expected[258], value = 0;
    unsigned long head = start, count = 0;
    memset(bytes, 0x71, sizeof bytes);
    memcpy(expected, bytes, sizeof bytes);
    for (unsigned long i = 0; i < cap; ++i) {
        const unsigned long front = (start + cap - 1 - i) % cap;
        reads = writes = 0;
        CHECK(PushFront(bytes, &items, &head, &count, (unsigned char)i));
        CHECK(!reads && writes == 1 && count == i + 1 && head == front);
        expected[1 + front] = (unsigned char)i;
        CHECK(!memcmp(bytes, expected, sizeof bytes));
    }
    reads = writes = 0;
    CHECK(!PushFront(bytes, &items, &head, &count, 0xb2));
    CHECK(!reads && !writes && head == start && count == cap);
    CHECK(!memcmp(bytes, expected, sizeof bytes));

    /* Prepending 0 through cap - 1 leaves 0 at the back. */
    for (unsigned long i = 0; i < cap; ++i) {
        value = (unsigned char)~i;
        reads = writes = 0;
        CHECK(Back(bytes, &items, head, count, &value));
        CHECK(reads == 1 && !writes && value == i);
        value = (unsigned char)~i;
        reads = writes = 0;
        CHECK(PopBack(bytes, &items, head, &count, &value));
        CHECK(reads == 1 && !writes && value == i && count == cap - i - 1);
    }
    value = 0xc5;
    reads = writes = 0;
    CHECK(!Back(bytes, &items, head, count, &value) && value == 0xc5);
    CHECK(!PopBack(bytes, &items, head, &count, &value) && value == 0xc5);
    CHECK(!reads && !writes && !count && !memcmp(bytes, expected, sizeof bytes));

    /* Use the FIFO operations on the same ring, crossing both ends of storage. */
    if (cap >= 3) {
        CHECK(Enqueue(bytes, &items, head, &count, 4));
        CHECK(Enqueue(bytes, &items, head, &count, 5));
        CHECK(PushFront(bytes, &items, &head, &count, 3));
        CHECK(Front(bytes, &items, head, count, &value) && value == 3);
        CHECK(PopBack(bytes, &items, head, &count, &value) && value == 5);
        CHECK(Dequeue(bytes, &items, &head, &count, &value) && value == 3);
        CHECK(head == start && count == 1);
        CHECK(Back(bytes, &items, head, count, &value) && value == 4);
    }
    return 0;
}

int main(void) {
    for (unsigned long cap = 0; cap <= 256; ++cap) {
        for (unsigned long start = 0; start < (cap ? cap : 1); ++start) {
            if (exercise(cap, start)) return 1;
        }
    }
    puts("deque passed at 257 capacities and every starting head");
    return 0;
}
