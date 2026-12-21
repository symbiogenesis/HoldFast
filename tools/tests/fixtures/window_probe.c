/* SPDX-License-Identifier: Apache-2.0 */

#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct windows {
    const uint8_t *first;
    const uint8_t *second;
};

#ifdef PROVIDER
struct windows select_windows(const uint8_t *owner) {
    struct windows views = {
        owner + LEFT,
        owner + RIGHT
    };
    return views;
}
#else
struct windows select_windows(const uint8_t *owner);

static unsigned consume(uint8_t *owner, int reverse) {
    struct windows views = select_windows(owner);
    owner[2] = 19;
    unsigned a, b;
    if (reverse) {
        b = views.second[0];
        owner[RIGHT] = 21;
        a = views.first[0];
        owner[0] = 20;
    } else {
        a = views.first[0];
        owner[0] = 20;
        b = views.second[0];
        owner[RIGHT] = 21;
    }
    return a ^ b;
}

int main(void) {
    printf("%zu\n", sizeof(struct windows));
    for (int reverse = 0; reverse < 2; ++reverse) {
        uint8_t owner[] = {1, 2, 3, 4, 5, 6, 7, 8};
        printf("%u", consume(owner, reverse));
        for (size_t i = 0; i < sizeof owner; ++i)
            printf(" %u", (unsigned)owner[i]);
        memset(owner, 0, sizeof owner);
        for (size_t i = 0; i < sizeof owner; ++i)
            if (owner[i] != 0) return 1;
        puts("");
    }
}
#endif
