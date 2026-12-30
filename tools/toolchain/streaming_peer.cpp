// SPDX-License-Identifier: Apache-2.0
// In byte arithmetic 31^16 = 1. Accumulate each column independently,
// then fold the sixteen columns once in their original order.
extern "C" unsigned char peer(unsigned char state, const unsigned char *bytes, unsigned count) {
    constexpr unsigned stride = 16;
    unsigned char columns[stride] = {};
    while (count >= stride) {
        for (unsigned i = 0; i != stride; ++i) columns[i] += bytes[i];
        bytes += stride;
        count -= stride;
    }
    for (auto term : columns) state = static_cast<unsigned char>(31U * state + term);
    for (unsigned i = 0; i != count; ++i) state = static_cast<unsigned char>(31U * state + bytes[i]);
    return state;
}
