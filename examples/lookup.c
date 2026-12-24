/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
#include <string.h>

int main(void) {
    unsigned char key_buffer[] = {91, 3, 8, 8, 92};
    const unsigned char original_bytes[] = {91, 3, 8, 8, 92};
    struct holdfast_span_byte sorted_keys = {
        .cursor = 1, .base = 1, .length = 3, .tag = 1, .perm_read = 1,
    };
    if (BinarySearch(key_buffer, &sorted_keys, 8) != 1) return 1;
    if (LowerBound(key_buffer, &sorted_keys, 6) != 1) return 2;
    if (BinarySearch(key_buffer, &sorted_keys, 6) != 3) return 3;
    if (memcmp(key_buffer, original_bytes, sizeof key_buffer)) return 4;
    puts("First 8 at index 1. Missing 6 inserts at index 1. Bytes unchanged.");
    return 0;
}
