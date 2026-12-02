/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
#include <string.h>

static struct holdfast_span_byte writable_span(unsigned long start, unsigned long length) {
    return (struct holdfast_span_byte){
        .cursor = start, .base = start, .length = length, .tag = 1, .perm_read = 1, .perm_write = 1,
    };
}

static int same_span(struct holdfast_span_byte left, struct holdfast_span_byte right) {
    return left.cursor == right.cursor && left.base == right.base && left.length == right.length
        && left.tag == right.tag && left.perm_read == right.perm_read && left.perm_write == right.perm_write;
}

static int same_pairs(
    const unsigned char *old_keys, const unsigned char *old_payloads,
    const unsigned char *keys, const unsigned char *payloads, unsigned long count
) {
    unsigned int used = 0U;
    for (unsigned long i = 0; i < count; ++i) {
        unsigned long j = 0;
        while (j < count && (
            (used & (1U << j)) != 0U || old_keys[i] != keys[j] || old_payloads[i] != payloads[j]
        )) {
            ++j;
        }
        if (j == count) {
            return 0;
        }
        used |= 1U << j;
    }
    return 1;
}

static int check_case(const unsigned char *before, unsigned long key_count, unsigned long payload_count) {
    unsigned char backing[12];
    memcpy(backing, before, sizeof(backing));
    struct holdfast_span_byte keys = writable_span(1, key_count);
    struct holdfast_span_byte payloads = writable_span(7, payload_count);
    int accepted = Sort(backing, &keys, &payloads);
    if (accepted != (key_count == payload_count && key_count <= 3)) {
        return 1;
    }
    if (!same_span(keys, writable_span(1, key_count))
        || !same_span(payloads, writable_span(7, payload_count))) {
        return 2;
    }
    if (!accepted) {
        return memcmp(before, backing, sizeof(backing)) == 0 ? 0 : 3;
    }
    for (unsigned long i = 1; i < key_count; ++i) {
        if (backing[i] > backing[1 + i]) {
            return 4;
        }
    }
    if (!same_pairs(before + 1, before + 7, backing + 1, backing + 7, key_count)) {
        return 5;
    }
    for (unsigned long i = 0; i < sizeof(backing); ++i) {
        if ((i < 1 || i >= 1 + key_count) && (i < 7 || i >= 7 + payload_count)
            && backing[i] != before[i]) {
            return 6;
        }
    }
    return 0;
}

int main(void) {
    const unsigned char key_values[] = {0, 1, 255};
    const unsigned char payload_values[] = {0, 17, 42};
    unsigned long cases = 0;

    for (unsigned int encoded = 0; encoded < 729U; ++encoded) {
        unsigned char before[12] = {33, 0, 0, 0, 58, 61, 75, 0, 0, 0, 83, 92};
        unsigned int remaining = encoded;
        for (unsigned long i = 0; i < 3; ++i) {
            before[1 + i] = key_values[remaining % 3U];
            remaining /= 3U;
            before[7 + i] = payload_values[remaining % 3U];
            remaining /= 3U;
        }
        for (unsigned long keys = 0; keys <= 4; ++keys) {
            for (unsigned long payloads = 0; payloads <= 4; ++payloads) {
                int failure = check_case(before, keys, payloads);
                if (failure != 0) {
                    return failure;
                }
                ++cases;
            }
        }
    }
    printf("%lu paired sort cases\n", cases);
    return 0;
}
