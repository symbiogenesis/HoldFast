/* SPDX-License-Identifier: Apache-2.0 */
/* Host replay of the [checked schedule](../rocq/streaming_schedule.v).
   Input and worker tables are generated from the same rows as the proof. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <threads.h>
#include <time.h>

struct range { unsigned start, count; };
struct plan {
    unsigned bytes, parts, lanes;
    const struct range *chunk, *worker;
};
/* INSERT TABLES */

struct pair { unsigned char weight, offset; };
struct job {
    unsigned id;
    int packed;
    struct range work;
    struct pair total;
    unsigned char incoming;
};
struct workspace {
    struct pair local[PARTS];
    struct job jobs[LANES];
    thrd_t threads[LANES];
    unsigned char staged[PARTS];
};
static struct workspace scratch;
static unsigned char data[INPUT], published[PARTS + 1];
static const struct plan *current;

static struct holdfast_span_byte view(unsigned i) {
    struct range r = current->chunk[i];
    return (struct holdfast_span_byte){
        .cursor = r.start, .base = r.start, .length = r.count, .tag = 1, .perm_read = 1,
    };
}

enum { AUTO, SCALAR, THREADED, PEER, PACKED, PACKED_THREADED };
enum { REDUCE = 16, SCAN = 32 };

/* The [column proof](../rocq/streaming_columns.v#equivalent) permits
   one full row plus the remaining bytes as input to the original helper. */
static struct pair summarize(unsigned i, int packed) {
    struct pair p = {0};
    struct holdfast_span_byte part = view(i);
    if (!packed) {
        p.offset = Summarize(data, &part, &p.weight);
        return p;
    }
    unsigned char columns[31] = {0};
    unsigned at = current->chunk[i].start, n = current->chunk[i].count;
    while (n >= 16) {
        for (unsigned j = 0; j < 16; ++j) columns[j] += data[at + j];
        at += 16;
        n -= 16;
    }
    for (unsigned j = 0; j < n; ++j) columns[16 + j] = data[at + j];
    part.cursor = part.base = 0;
    part.length = 16 + n;
    p.offset = Summarize(columns, &part, &p.weight);
    return p;
}

static int reduce_job(void *argument) {
    struct job *job = argument;
    struct pair p = {1, 0};
    for (unsigned j = 0; j < job->work.count; ++j) {
        unsigned i = job->work.start + j;
        struct pair *q = &scratch.local[i];
        *q = summarize(i, job->packed);
        p.offset = Compose(p.weight, p.offset, q->weight, q->offset, &p.weight);
    }
    job->total = p;
    return (int)job->id + REDUCE;
}

static int scan_job(void *argument) {
    const struct job *job = argument;
    unsigned char state = job->incoming;
    for (unsigned j = 0; j < job->work.count; ++j) {
        unsigned i = job->work.start + j;
        struct pair p = scratch.local[i];
        state = Advance(state, p.weight, p.offset);
        scratch.staged[i] = state;
    }
    return (int)job->id + SCAN;
}

/* Always join every started thread. The failure controls discard evidence
   only after the actual join so that no worker outlives its storage. */
static unsigned char phase(int kind, int drop) {
    thrd_start_t task = kind == REDUCE ? reduce_job : scan_job;
    unsigned n = 1;
    for (; n < current->lanes; ++n)
        if (thrd_create(&scratch.threads[n], task, &scratch.jobs[n]) != thrd_success) break;
    unsigned char joined[LANES] = {0};
    for (unsigned i = 0; i < n; ++i) {
        int result = 0;
        if (i == 0) result = task(&scratch.jobs[0]);
        else if (thrd_join(scratch.threads[i], &result) != thrd_success) abort();
        joined[i] = (drop != kind || i + 1 != current->lanes) && result == kind + (int)i;
    }
    unsigned mask = 0;
    for (unsigned i = current->lanes; i > 0; --i) mask = 2 * mask + joined[i - 1];
    return (unsigned char)mask;
}

#ifdef COMPARE_PEER
extern unsigned char peer(unsigned char state, const unsigned char *bytes, unsigned count);
#endif

static unsigned char dispatch(int request, int available, int drop, unsigned char seed,
                              unsigned char *up, unsigned char *down) {
    *up = *down = 0;
#ifdef COMPARE_PEER
    if (request == PEER) {
        for (unsigned i = 0; i < current->parts; ++i) {
            struct range r = current->chunk[i];
            seed = peer(seed, data + r.start, r.count);
            published[i] = seed;
        }
        published[current->parts] = seed;
        return PEER;
    }
#endif
    if (request != AUTO && request != SCALAR && request != THREADED &&
        request != PACKED && request != PACKED_THREADED) return 0;
#ifdef SCALAR_ONLY
    if (request != SCALAR) return 0;
#endif
    if (!available && (request == THREADED || request == PACKED_THREADED)) return 0;
    if (request == PACKED) {
        for (unsigned i = 0; i < current->parts; ++i) {
            struct pair p = summarize(i, 1);
            seed = Advance(seed, p.weight, p.offset);
            published[i] = seed;
        }
        published[current->parts] = seed;
        return PACKED;
    }
    if (!available || request == SCALAR) {
        for (unsigned i = 0; i < current->parts; ++i) {
            struct holdfast_span_byte part = view(i);
            seed = Update(data, seed, &part);
            published[i] = seed;
        }
        published[current->parts] = seed;
        return SCALAR;
    }

    unsigned all = (1U << current->lanes) - 1;
    for (unsigned i = 0; i < current->lanes; ++i)
        scratch.jobs[i] = (struct job){.id = i, .work = current->worker[i],
                                       .packed = request == PACKED_THREADED};
    *up = phase(REDUCE, drop);
    if (*up != all) return 0;
    for (unsigned i = 0; i < current->lanes; ++i) {
        struct job *job = &scratch.jobs[i];
        job->incoming = seed;
        seed = Advance(seed, job->total.weight, job->total.offset);
    }
    *down = phase(SCAN, drop);
    if (*down != all) return 0;
    memcpy(published, scratch.staged, current->parts);
    published[current->parts] = seed;
    return request == PACKED_THREADED ? PACKED_THREADED : THREADED;
}

static unsigned char octet(unsigned i) {
    return (unsigned char)(37U * i + i / 5U + 11U);
}

static void report(int request, int available, int drop, unsigned char seed) {
    memset(published, 0xa5, sizeof(published));
    unsigned char row[3];
    row[0] = dispatch(request, available, drop, seed, &row[1], &row[2]);
    if (fwrite(row, 1, 3, stdout) != 3 ||
        fwrite(published, 1, current->parts + 1, stdout) != current->parts + 1) abort();
    for (unsigned i = current->parts + 1; i < sizeof(published); ++i)
        if (published[i] != 0xa5) abort();
}

#ifdef MEASURE
static long long timestamp(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return (long long)t.tv_sec * 1000000000 + t.tv_nsec;
}

static void sample(unsigned trial) {
    unsigned char expected[PARTS + 1], up, down;
    /* Read the [independent prefixes](streaming_schedule.py#_oracle) before timing any route. */
    if (fread(expected, 1, current->parts + 1, stdin) != current->parts + 1) abort();
    /* Rotate route order through an initial round, a warm-up and five samples. */
    for (unsigned round = 0; round < 7; ++round) {
        for (unsigned k = 0; k < 5; ++k) {
            int route = (int)((k + round) % 5) + 1;
            unsigned mask = route == THREADED || route == PACKED_THREADED ? (1U << current->lanes) - 1 : 0;
            memset(published, 0xa5, sizeof(published));
            long long start = timestamp();
            int actual = dispatch(route == THREADED ? AUTO : route, 1, 0, 0, &up, &down);
            long long elapsed = timestamp() - start;
            if (actual != route || up != mask || down != mask ||
                memcmp(expected, published, current->parts + 1)) abort();
            if (round != 1)
                fprintf(stderr, "%u %u %d %lld\n", trial, round, actual, elapsed);
        }
    }
}
#endif

int main(void) {
#ifdef SIZE_PROBE
    int request = getchar();
    if (request == EOF) abort();
#else
    fprintf(stderr, "%zu %zu %zu\n", sizeof(scratch), sizeof(data), sizeof(published));
#endif
    for (unsigned i = 0; i < sizeof(schedules) / sizeof(schedules[0]); ++i) {
        current = &schedules[i];
        for (unsigned j = 0; j < current->bytes; ++j) data[j] = octet(j);
#ifdef SIZE_PROBE
        report(request, 1, 0, 0);
#else
#ifdef MEASURE
        sample(i);
        const unsigned seeds = 1;
#else
        const unsigned seeds = 256;
#endif
        for (unsigned s = 0; s < seeds; ++s) {
            for (int enabled = 0; enabled <= 1; ++enabled)
                for (int requested = AUTO; requested <= THREADED; ++requested)
                    report(requested, enabled, 0, (unsigned char)s);
            report(AUTO, 1, REDUCE, (unsigned char)s);
            report(AUTO, 1, SCAN, (unsigned char)s);
            report(PACKED, 1, 0, (unsigned char)s);
            report(PACKED_THREADED, 1, 0, (unsigned char)s);
            report(PACKED_THREADED, 0, 0, (unsigned char)s);
#ifdef COMPARE_PEER
            report(PEER, 1, 0, (unsigned char)s);
#endif
        }
#endif
        for (unsigned j = 0; j < current->bytes; ++j)
            if (data[j] != octet(j)) abort();
    }
    return fflush(stdout) == 0 ? 0 : 1;
}
