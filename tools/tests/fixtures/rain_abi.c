/* SPDX-License-Identifier: Apache-2.0 */
/* [Rain gauge ABI](../../../docs/language/application-profile.md#rain-gauge-application). */
#include <limits.h>
#include <stddef.h>
#include <stdint.h>

_Static_assert(sizeof(size_t) == 8 && sizeof(long) == 8 && CHAR_BIT == 8, "LP64");
_Static_assert(_Generic(&ValidRain, int (*)(uint16_t): 1, default: 0), "validator");
_Static_assert(_Generic(&RainBand, uint8_t (*)(uint16_t): 1, default: 0), "band");

#define CHECK_WIDTH(fn, type, low, high) do {                             \
    _Static_assert(_Generic(&fn, type (*)(type): 1, default: 0), #fn);    \
    type (*volatile call)(type) = &fn;                                    \
    if (call(low) != (low) || call(0) != 0 || call(high) != (high))        \
        return 0;                                                         \
} while (0)

static int check_widths(void) {
    CHECK_WIDTH(EchoU8, uint8_t, 0, UINT8_MAX);
    CHECK_WIDTH(EchoU16, uint16_t, 0, UINT16_MAX);
    CHECK_WIDTH(EchoU32, uint32_t, 0, UINT32_MAX);
    CHECK_WIDTH(EchoU64, uint64_t, 0, UINT64_MAX);
    CHECK_WIDTH(EchoSize, size_t, 0, SIZE_MAX);
    CHECK_WIDTH(EchoI8, int8_t, INT8_MIN, INT8_MAX);
    CHECK_WIDTH(EchoI16, int16_t, INT16_MIN, INT16_MAX);
    CHECK_WIDTH(EchoI32, int32_t, INT32_MIN, INT32_MAX);
    CHECK_WIDTH(EchoI64, int64_t, INT64_MIN, INT64_MAX);
    return 1;
}

#ifndef RAIN_NODE
#include <stdio.h>

int main(void) {
    if (!check_widths()) return 1;
    for (unsigned value = 0; value <= UINT16_MAX; ++value) {
        int band = ValidRain(value) ? RainBand(value) : 255;
        int expected = value >= 1000 ? 255 : (value != 0) + (value >= 100);
        if (band != expected) return 2;
    }
    puts("65536 inputs, 9 widths");
    return 0;
}
#endif
