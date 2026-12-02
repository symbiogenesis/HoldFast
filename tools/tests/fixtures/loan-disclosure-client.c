/* SPDX-License-Identifier: Apache-2.0 */
#include "loan-disclosure.h"

static const unsigned close_order[][RING_WIDTH] = DISCLOSURE_SCHEDULES;

void flush_batch(struct counter_batch batch)
{
    for (unsigned ring = 0; ring < RING_COUNT; ++ring)
        for (unsigned step = 0; step < RING_WIDTH; ++step)
            close_counter(batch.handles[ring][close_order[batch.tag][step]]);
}
