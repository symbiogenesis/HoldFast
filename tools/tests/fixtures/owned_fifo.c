/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>

typedef struct holdfast_Job Job;
typedef struct holdfast_slots_Job Run;
typedef unsigned long Index;

#define CHECK(condition) do { if (!(condition)) { \
    fprintf(stderr, "line %d: %s at capacity %lu, head %lu, count %lu\n", \
            __LINE__, #condition, cap, head, count); return 1; \
} } while (0)

enum { LIMIT = 32 };

static Job job(Index i) {
    /* Equal priorities and distinct tickets exercise both fields. */
    return (Job){0xa0000000u + (unsigned int)i, (unsigned char)(i % 3)};
}

static int same(Job x, Job y) {
    return x.Ticket == y.Ticket && x.Priority == y.Priority;
}

static int move(Index cap, Index head, Index count) {
    Job from[LIMIT], to[LIMIT], scratch[LIMIT];
    const Job guard = {0x12345678u, 0x55};
    const Index high = cap - head, low = head;
    Run tail = holdfast_slots_Job_init(head, high, from + head, NULL);
    Run wrap = holdfast_slots_Job_init(0, low, from, NULL);
    Run first = holdfast_slots_Job_init(cap, high, to, scratch);
    Run second = holdfast_slots_Job_init(cap + high, low, to + high, scratch + high);
    for (Index i = 0; i < LIMIT; ++i) to[i] = scratch[i] = guard;

    /* Initialize only the occupied source slots. Derive the split by
       appending one job at a time, independently of the proof formula. */
    for (Index i = 0; i < count; ++i) {
        Run *run = (head + i) % cap >= head ? &tail : &wrap;
        CHECK(!holdfast_slots_Job_push(run, job(i)));
    }
    const Index before = tail.live_count, after = wrap.live_count;
    staged = committed = 0;
    MoveJobs(&tail, &wrap, &first, &second, before, after);
    CHECK(staged == count && committed == count);
    CHECK(!tail.live_count && !wrap.live_count);
    CHECK(first.live_count == before && second.live_count == after);
    CHECK(!first.has_rep_copy && !second.has_rep_copy);
    for (Index i = 0; i < count; ++i) {
        CHECK(source_index[i] == (head + i) % cap && destination_index[i] == cap + i);
        CHECK(same(scratch[i], job(i)));
    }
    for (Index i = count; i < LIMIT; ++i) {
        CHECK(same(to[i], guard) && same(scratch[i], guard));
    }

    /* Reinitialize both donor ranges before consuming the destination. */
    for (Index i = 0; i < high; ++i) CHECK(!holdfast_slots_Job_push(&tail, guard));
    for (Index i = 0; i < low; ++i) CHECK(!holdfast_slots_Job_push(&wrap, guard));
    for (Index i = 0; i < count; ++i) {
        Job item = i < high ? holdfast_slots_Job_read(&first, i)
                            : holdfast_slots_Job_read(&second, i - high);
        CHECK(same(item, job(i)));
    }
    return 0;
}

int main(void) {
    for (Index c = 0; c <= LIMIT; ++c) {
        for (Index h = 0; h == 0 || h < c; ++h) {
            for (Index n = 0; n <= c; ++n) if (move(c, h, n)) return 1;
        }
    }
    puts("all FIFO job layouts through 32 slots");
    return 0;
}
