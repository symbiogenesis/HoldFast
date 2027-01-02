/* SPDX-License-Identifier: Apache-2.0 */
/* [Observed grant lifecycle](../../../docs/tooling/model-checking.md#checking-every-edge). */
#include <stdio.h>
#include <string.h>
#include "arena_trial.h"

static hf_arena_t arena;
static int cancelled, refused, released, stale;

static const char *boolean(int value)
{
    return value ? "true" : "false";
}

static void observe(const char *action)
{
    /* Cancellation and release describe the first grant even after reset. */
    if (arena.generation == 1U) {
        cancelled = arena.cancelled;
        released = arena.release_gate_passed;
    }
    printf("{\"action\":%s,\"state\":{\"deviceGrant\":%s,\"cancelled\":%s,"
           "\"resetRefused\":%s,\"releasePassed\":%s,\"reissued\":%s,\"staleCompletion\":%s}}\n",
           action, boolean(arena.device_grant.live), boolean(cancelled), boolean(refused),
           boolean(released), boolean(arena.generation == 2U), boolean(stale));
}

int main(void)
{
    char action[32];
    hf_arena_init(&arena);
    if (hf_arena_submit_device(&arena, 0U, 8U, 8U, 1, FAULT) != HF_ARENA_OK ||
        arena.generation != 1U) return 1;
    observe("null");
    while (fgets(action, sizeof action, stdin)) {
        if (strcmp(action, "RequestCancel\n") == 0) {
            if (hf_arena_cancel_device(&arena) != HF_ARENA_OK) return 1;
            observe("\"RequestCancel\"");
        } else if (strcmp(action, "AttemptResetWhileLive\n") == 0) {
            hf_arena_t before = arena;
            refused = hf_arena_try_reset(&arena, FAULT) == HF_ARENA_ERR_GRANT_LIVE &&
                      hf_arena_state_equal(&arena, &before);
            observe("\"AttemptResetWhileLive\"");
        } else if (strcmp(action, "ObserveTerminal\n") == 0) {
            if (hf_arena_complete_device(&arena, 1U, FAULT) != HF_ARENA_OK) return 1;
            observe("\"ObserveTerminal\"");
        } else if (strcmp(action, "Release\n") == 0) {
            if (hf_arena_pass_release_gate(&arena, FAULT) != HF_ARENA_OK) return 1;
            observe("\"Release\"");
        } else if (strcmp(action, "ResetAndReissue\n") == 0) {
            if (hf_arena_try_reset(&arena, FAULT) != HF_ARENA_OK ||
                hf_arena_submit_device(&arena, 0U, 8U, 8U, 1, FAULT) != HF_ARENA_OK) return 1;
            observe("\"ResetAndReissue\"");
        } else if (strcmp(action, "ObserveLateCompletion\n") == 0) {
            stale = hf_arena_complete_device(&arena, 1U, FAULT) == HF_ARENA_ERR_STALE_GEN;
            observe("\"ObserveLateCompletion\"");
        } else {
            return 2;
        }
    }
    return ferror(stdin) || fflush(stdout) != 0;
}
