/* SPDX-License-Identifier: Apache-2.0 */
/* [Recorded call boundaries](../../../docs/tooling/model-checking.md#checking-every-event). */
#include <stdio.h>
#include <string.h>
#include "vos_copy_service.h"

static vos_copy_ring ring;
static unsigned char previous[sizeof ring];
static size_t length = 99;
static uint32_t request = 99;
static uint8_t destination[2] = {99, 99};
static uint32_t signal_out = 99;

static void observe(const char *action, int ok)
{
    printf("{\"action\":%s,\"state\":{\"produced\":%u,\"consumed\":%u,"
           "\"first\":%u,\"second\":%u,\"length\":%zu,\"request\":%u,"
           "\"value\":%u,\"suffix\":%u,\"signal\":%u,\"ringChanged\":%s,\"ok\":%s}}\n",
           action, ring.hdr.Produced, ring.hdr.Consumed,
           (unsigned)ring.backing[VOS_COPY_META_BYTES],
           (unsigned)ring.backing[VOS_COPY_META_BYTES + VOS_COPY_MAX_PAYLOAD],
           length, (unsigned)request, (unsigned)destination[0], (unsigned)destination[1],
           (unsigned)signal_out, memcmp(previous, &ring, sizeof ring) != 0 ? "true" : "false",
           ok == 1 ? "true" : ok == 0 ? "false" : "null");
}

int main(void)
{
    char action[32];
    uint32_t issued = 0;
    if (vos_copy_init_generation(&ring, 1) != 1) return 1;
    memcpy(previous, &ring, sizeof ring);
    observe("null", 0);
    while (fgets(action, sizeof action, stdin)) {
        uint8_t source = 0;
        memcpy(previous, &ring, sizeof ring);
        if (strcmp(action, "Submit\n") == 0) {
            ++issued;
            source = (uint8_t)(40u + issued);
            observe("\"Submit\"", vos_copy_submit(&ring, 1, issued, 0, &source, 1, 1, &signal_out));
        } else if (strcmp(action, "Duplicate\n") == 0) {
            observe("\"Duplicate\"", vos_copy_submit(&ring, 1, issued, 0, &source, 1, 1, &signal_out));
        } else if (strcmp(action, "WrongGeneration\n") == 0) {
            observe("\"WrongGeneration\"", vos_copy_submit(&ring, 2, 3, 0, &source, 1, 1, &signal_out));
        } else if (strcmp(action, "EmptyTake\n") == 0) {
            observe("\"EmptyTake\"", vos_copy_take(&ring, destination, 1, &length, &request));
        } else if (strcmp(action, "ShortTake\n") == 0) {
            observe("\"ShortTake\"", vos_copy_take(&ring, destination, 0, &length, &request));
        } else if (strcmp(action, "Take\n") == 0) {
            observe("\"Take\"", vos_copy_take(&ring, destination, 1, &length, &request));
        } else if (strcmp(action, "TakeWithSpace\n") == 0) {
            observe("\"TakeWithSpace\"", vos_copy_take(&ring, destination, 2, &length, &request));
        } else {
            return 2;
        }
    }
    return ferror(stdin) || fflush(stdout) != 0;
}
