// SPDX-License-Identifier: Apache-2.0
// Independent bounded-call oracle for the [worker](../../../docs/language/reference.md#ownership-loops)
// and [publication](../../../docs/assurance/verification-strategy.md#bounded-publication-retries).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned long Word;
typedef struct { Word failures, frame; } Slot;
typedef struct { unsigned success, error; } Result;

static char trace[64];
static size_t used;

static void event(char code)
{
    if (used >= sizeof trace - 1) abort();
    trace[used++] = code;
    trace[used] = '\0';
}

int Done(Word job)
{
    event('D');
    return job == 0;
}

Word Advance(Word job)
{
    if (job == 0) abort();
    event('A');
    return job - 1;
}

Result TryPublish(Slot *slot)
{
    event('P');
    if (slot->failures == 0) {
        event('S');
        return (Result){1, 0};
    }
    event('W');
    --slot->failures;
    return (Result){0, (unsigned)(17 + slot->failures)};
}

Word BaselineWork(Word job, Word budget)
{
    for (Word i = 0; i < budget; ++i) {
        if (Done(job)) break;
        job = Advance(job);
    }
    return job;
}

Result BaselinePublish(Slot *slot, Word budget)
{
    for (Word i = 1; i < budget; ++i) {
        Result outcome = TryPublish(slot);
        if (outcome.success) return outcome;
    }
    return TryPublish(slot);
}

extern Word Work(Word, Word);
extern Result Publish(Slot *, Word);

static void worker(Word job, Word budget, Word remaining, const char *events)
{
    used = 0;
    trace[0] = '\0';
    if (BaselineWork(job, budget) != remaining || strcmp(trace, events)) abort();
    used = 0;
    trace[0] = '\0';
    if (Work(job, budget) != remaining || strcmp(trace, events)) abort();
}

static void publish(Word failures, Word budget, unsigned success, unsigned error,
                    Word remaining, const char *events)
{
    for (int i = 0; i < 2; ++i) {
        used = 0;
        trace[0] = '\0';
        Slot slot = {failures, 0xBAD};
        Result result = i ? Publish(&slot, budget) : BaselinePublish(&slot, budget);
        if (result.success != success || result.error != error ||
            slot.failures != remaining || slot.frame != 0xBAD || strcmp(trace, events)) abort();
    }
}

int main(void)
{
    worker(4, 0, 4, "");
    worker(0, 5, 0, "D");
    worker(2, 7, 0, "DADAD");
    worker(5, 2, 3, "DADA");
    worker(2, 2, 0, "DADA");
    publish(0, 4, 1, 0, 0, "PS");
    publish(2, 5, 1, 0, 0, "PWPWPS");
    publish(2, 3, 1, 0, 0, "PWPWPS");
    publish(9, 1, 0, 25, 8, "PW");
    publish(9, 4, 0, 22, 5, "PWPWPWPW");
    puts("worker and publication traces agree");
    return 0;
}
