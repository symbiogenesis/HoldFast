/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
#include "loan-disclosure.h"

struct counter_loan {
    unsigned value;
    unsigned *destination;
};

static const unsigned route_tag[] = DISCLOSURE_TAGS;

void close_counter(struct counter_loan *handle)
{
    *handle->destination = handle->value;
}

static void run_batch(unsigned route)
{
    unsigned owners[RING_COUNT][RING_WIDTH];
    struct counter_loan loans[RING_COUNT][RING_WIDTH];
    struct counter_batch batch = {.tag = route_tag[route]};
    for (unsigned ring = 0; ring < RING_COUNT; ++ring) {
        unsigned child = route % RING_WIDTH;
        unsigned parent = (child + 1) % RING_WIDTH;
        route /= RING_WIDTH;
        for (unsigned i = 0; i < RING_WIDTH; ++i) {
            owners[ring][i] = 100 * ring + 10 * (i + 1);
            batch.handles[ring][i] = &loans[ring][i];
            loans[ring][i].destination = &owners[ring][i];
            loans[ring][i].value = owners[ring][i] + i + 1;
        }
        loans[ring][child].destination = &loans[ring][parent].value;
        loans[ring][child].value = loans[ring][parent].value + child + 1;
    }
    flush_batch(batch);
    for (unsigned ring = 0; ring < RING_COUNT; ++ring)
        for (unsigned i = 0; i < RING_WIDTH; ++i)
            printf("%u%c", owners[ring][i], i + 1 == RING_WIDTH && ring + 1 == RING_COUNT ? '\n' : ' ');
}

int main(void)
{
    for (unsigned route = 0; route < sizeof(route_tag) / sizeof(route_tag[0]); ++route)
        run_batch(route);
    return 0;
}
