/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
#include <string.h>

int main(void) {
    unsigned char bytes[] = {91, 3, 8, 8, 92};
    const unsigned char before[] = {91, 3, 8, 8, 92};
    struct holdfast_span_byte keys = {
        .cursor = 1, .base = 1, .length = 3, .tag = 1, .perm_read = 1,
    };
    if (BinarySearch(bytes, &keys, 8) != 1) return 1;
    if (LowerBound(bytes, &keys, 6) != 1) return 2;
    if (BinarySearch(bytes, &keys, 6) != 3) return 3;
    if (memcmp(bytes, before, sizeof bytes)) return 4;
    puts("First 8 at index 1. Missing 6 inserts at index 1. Bytes unchanged.");
    return 0;
}
