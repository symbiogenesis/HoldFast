/* SPDX-License-Identifier: Apache-2.0 */
/* [Recorded call boundaries](../../../docs/tooling/model-checking.md#checking-every-event). */
#include <stdio.h>
#include "vos_copy_service.h"

static vos_copy_ring ring;
static size_t length = 99;
static uint32_t request = 99;
static uint8_t value = 99;

static void observe(const char *action, int ok)
{
    printf("{\"action\":%s,\"state\":{\"produced\":%u,\"consumed\":%u,"
           "\"first\":%u,\"second\":%u,\"length\":%zu,\"request\":%u,"
           "\"value\":%u,\"ok\":%s}}\n",
           action, ring.hdr.Produced, ring.hdr.Consumed,
           (unsigned)ring.backing[VOS_COPY_META_BYTES],
           (unsigned)ring.backing[VOS_COPY_META_BYTES + 4096u],
           length, (unsigned)request, (unsigned)value, ok ? "true" : "false");
}

int main(void)
{
    uint32_t signal = 0;
    uint8_t source = 41;
    if (!vos_copy_init_generation(&ring, 1)) return 1;
    observe("null", 0);
    observe("\"Submit\"", vos_copy_submit(&ring, 1, 1, 0, &source, 1, 1, &signal));
    source = 42;
    observe("\"Submit\"", vos_copy_submit(&ring, 1, 2, 0, &source, 1, 1, &signal));
    source = 0;
    observe("\"Duplicate\"", vos_copy_submit(&ring, 1, 2, 0, &source, 1, 1, &signal));
    observe("\"ShortTake\"", vos_copy_take(&ring, &value, 0, &length, &request));
    observe("\"Take\"", vos_copy_take(&ring, &value, 1, &length, &request));
    observe("\"Take\"", vos_copy_take(&ring, &value, 1, &length, &request));
    return 0;
}
