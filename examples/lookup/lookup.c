/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
#include <string.h>

int main(void) {
    unsigned char key_buffer[] = {91, 3, 8, 8, 92};
    const unsigned char original_bytes[] = {91, 3, 8, 8, 92};
    struct holdfast_span_byte sorted_keys = {
        .cursor = 1, .base = 1, .length = 3, .tag = 1, .perm_read = 1,
    };
    holdfast_expect("first-duplicate", BinarySearch(key_buffer, &sorted_keys, 8) == 1);
    holdfast_expect("insertion-point", LowerBound(key_buffer, &sorted_keys, 6) == 1);
    holdfast_expect("missing-sentinel", BinarySearch(key_buffer, &sorted_keys, 6) == 3);
    holdfast_expect("input-unchanged", memcmp(key_buffer, original_bytes, sizeof key_buffer) == 0);
    puts("First 8 at index 1. Missing 6 inserts at index 1. Bytes unchanged.");
    return 0;
}
