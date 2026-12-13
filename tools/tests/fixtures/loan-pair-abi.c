/* SPDX-License-Identifier: Apache-2.0 */
/* Independent native probe of the [paired view contract](../../../docs/language/loan-analysis.md#opaque-loan-interfaces). */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

struct view {
    const uint8_t *base;
    size_t length;
};

struct pair {
    struct view handles[2];
    uint8_t tag;
};

struct pair select_pair(unsigned row, const uint8_t *x, const uint8_t *y);

#ifdef PAIR_ROUTES
struct pair select_pair(unsigned row, const uint8_t *x, const uint8_t *y)
{
    static const uint8_t routes[][4] = PAIR_ROUTES;
    const uint8_t *route = routes[row];
    const uint8_t *owners[] = { x, y };
    struct pair result;
    for (unsigned i = 0; i < 2; ++i) {
        result.handles[i].base = owners[route[i]];
        result.handles[i].length = route[2] == i ? 1 : 2;
    }
    result.tag = route[3];
    return result;
}
#else
int main(void)
{
    static const uint8_t orders[][2] = PAIR_ORDERS;
    const uint8_t x[] = { 11, 12 }, y[] = { 41, 42 };
    printf("%zu %zu %zu %zu %zu\n", sizeof(struct pair), _Alignof(struct pair),
           sizeof(struct view), offsetof(struct pair, tag), sizeof(orders));
    for (unsigned row = 0; row < PAIR_COUNT; ++row) {
        struct pair pair = select_pair(row, x, y);
        if (pair.tag >= sizeof(orders) / sizeof(orders[0]))
            return 1;
        const uint8_t *order = orders[pair.tag];
        unsigned reads[] = { 0, 0 }, sample = 0;
        for (unsigned i = 0; i < 2; ++i) {
            const struct view *v = &pair.handles[i];
            if (!v->length || (v->base != x && v->base != y))
                return 2;
            ++reads[v->base == y];
            sample ^= v->base[0];
        }
        /* A returned subslice expires before its parent under this interface. */
        if (order[0] > 1 || order[1] > 1 || order[0] == order[1])
            return 3;
        if (pair.handles[order[0]].length > pair.handles[order[1]].length)
            return 4;
        printf("%u %u %u %u\n", (unsigned)pair.tag, reads[0], reads[1], sample);
    }
    return 0;
}
#endif
