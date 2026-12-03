/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
#include <stdlib.h>
#include "loan-disclosure.h"

struct counter_loan {
    unsigned value;
    unsigned *destination;
};

static uint8_t cleanup_tag(unsigned route, const unsigned children[RING_COUNT])
{
#if defined(DISCLOSURE_TAGS)
    static const uint8_t tags[] = DISCLOSURE_TAGS;
    (void)children;
    return tags[route];
#elif defined(DISCLOSURE_LOCAL)
    _Static_assert(RING_COUNT <= 8, "local cuts must fit in the public tag");
    (void)route;
    uint8_t tag = 0;
    for (unsigned ring = 0; ring < RING_COUNT; ++ring) {
        unsigned local_cut = children[ring] == 0;
        tag = (uint8_t)(tag | (local_cut << ring));
    }
    return tag;
#else
    _Static_assert(RING_COUNT < RING_WIDTH && RING_COUNT <= UINT8_MAX,
                   "one joint cut must fit in the public tag");
    (void)route;
    unsigned ring_count = RING_COUNT;
#ifdef DISCLOSURE_DROP_CHOICE
    --ring_count;
#endif
    uint8_t occupied[RING_COUNT + 1] = {0};
    for (unsigned ring = 0; ring < ring_count; ++ring)
        if (children[ring] <= ring_count)
            occupied[children[ring]] = 1;
    for (unsigned cut = 0; cut <= ring_count; ++cut)
        if (!occupied[cut])
            return (uint8_t)cut;
    abort();
#endif
}

void close_counter(struct counter_loan *handle)
{
    *handle->destination = handle->value;
}

static void run_batch(unsigned route)
{
    unsigned owners[RING_COUNT][RING_WIDTH];
    unsigned children[RING_COUNT];
    struct counter_loan loans[RING_COUNT][RING_WIDTH];
    struct counter_batch batch;
    unsigned choices = route;
    for (unsigned ring = 0; ring < RING_COUNT; ++ring) {
        unsigned child = choices % RING_WIDTH;
        unsigned parent = (child + 1) % RING_WIDTH;
        choices /= RING_WIDTH;
        children[ring] = child;
        for (unsigned i = 0; i < RING_WIDTH; ++i) {
            owners[ring][i] = 100 * ring + 10 * (i + 1);
            batch.handles[ring][i] = &loans[ring][i];
            loans[ring][i].destination = &owners[ring][i];
            loans[ring][i].value = owners[ring][i] + i + 1;
        }
        loans[ring][child].destination = &loans[ring][parent].value;
        loans[ring][child].value = loans[ring][parent].value + child + 1;
    }
    batch.tag = cleanup_tag(route, children);
    flush_batch(batch);
    printf("%u ", (unsigned)batch.tag);
    for (unsigned ring = 0; ring < RING_COUNT; ++ring)
        for (unsigned i = 0; i < RING_WIDTH; ++i)
            printf("%u%c", owners[ring][i], i + 1 == RING_WIDTH && ring + 1 == RING_COUNT ? '\n' : ' ');
}

int main(void)
{
    unsigned routes = 1;
    for (unsigned ring = 0; ring < RING_COUNT; ++ring)
        routes *= RING_WIDTH;
    report_disclosure_layout();
    for (unsigned route = 0; route < routes; ++route)
        run_batch(route);
    return 0;
}
