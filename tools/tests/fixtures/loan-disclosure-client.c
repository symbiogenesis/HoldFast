/* SPDX-License-Identifier: Apache-2.0 */
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include "loan-disclosure.h"

static const uint8_t close_order[][RING_COUNT][RING_WIDTH] = DISCLOSURE_SCHEDULES;

void report_disclosure_layout(void)
{
    printf("%zu %zu %zu %zu %zu\n",
           sizeof(struct counter_batch), _Alignof(struct counter_batch),
           offsetof(struct counter_batch, tag), sizeof(((struct counter_batch *)0)->tag),
           sizeof close_order);
}

void flush_batch(struct counter_batch batch)
{
    if (batch.tag >= sizeof close_order / sizeof close_order[0])
        abort();
    for (unsigned ring = 0; ring < RING_COUNT; ++ring)
        for (unsigned step = 0; step < RING_WIDTH; ++step)
            close_counter(batch.handles[ring][close_order[batch.tag][ring][step]]);
}
