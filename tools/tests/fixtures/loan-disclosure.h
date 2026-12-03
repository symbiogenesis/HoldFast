/* SPDX-License-Identifier: Apache-2.0 */
#ifndef HOLDFAST_LOAN_DISCLOSURE_H
#define HOLDFAST_LOAN_DISCLOSURE_H

#include <stdint.h>

struct counter_loan;

#ifndef RING_WIDTH
#define RING_WIDTH 3
#endif
#ifndef RING_COUNT
#define RING_COUNT 1
#endif

struct counter_batch {
    struct counter_loan *handles[RING_COUNT][RING_WIDTH];
    uint8_t tag;
};

void close_counter(struct counter_loan *handle);
void flush_batch(struct counter_batch batch);
void report_disclosure_layout(void);

#endif
