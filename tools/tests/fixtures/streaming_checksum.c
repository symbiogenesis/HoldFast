/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
#include <string.h>

static unsigned char reference_digest(
    unsigned char seed, const unsigned char *input, unsigned long length
) {
    unsigned int weighted = 0;
    unsigned int weight = 1;
    for (unsigned long i = length; i > 0; --i) {
        weighted = (weighted + input[i - 1] * weight) % 256U;
        weight = (weight * 31U) % 256U;
    }
    return (unsigned char)((seed * weight + weighted) % 256U);
}

static unsigned char update_chunk(
    unsigned char *backing, unsigned char state, unsigned long start, unsigned long length
) {
    struct holdfast_span_byte chunk = {
        .cursor = start, .base = start, .length = length, .tag = 1, .perm_read = 1, .perm_write = 0,
    };
    return Update(backing, state, &chunk);
}

int main(void) {
    const unsigned char original[] = {91, 0, 255, 3, 253, 6, 6, 42, 1, 99};
    unsigned char backing[sizeof(original)];
    memcpy(backing, original, sizeof(original));
    unsigned long trials = 0;

    for (unsigned int seed = 0; seed < 256U; ++seed) {
        for (unsigned long length = 0; length <= sizeof(backing) - 2; ++length) {
            unsigned char initial = (unsigned char)seed;
            unsigned char expected = reference_digest(initial, original + 1, length);
            if (update_chunk(backing, initial, 1, length) != expected) {
                return 1;
            }
            unsigned long partitions = length == 0 ? 1 : 1UL << (length - 1);
            for (unsigned long cuts = 0; cuts < partitions; ++cuts) {
                unsigned long start = 0;
                unsigned char state = initial;
                for (unsigned long end = 1; end <= length; ++end) {
                    if (end == length || (cuts & (1UL << (end - 1))) != 0) {
                        state = update_chunk(backing, state, 1 + start, 0);
                        state = update_chunk(backing, state, 1 + start, end - start);
                        if (state != reference_digest(initial, original + 1, end)) {
                            return 2;
                        }
                        start = end;
                    }
                }
                if (update_chunk(backing, state, 1 + length, 0) != expected) {
                    return 3;
                }
                ++trials;
            }
        }
    }

    if (memcmp(backing, original, sizeof(original)) != 0) {
        return 4;
    }
    printf("%lu partitions\n", trials);
    return 0;
}
