/* SPDX-License-Identifier: Apache-2.0 */
/* [Independent observations](../../../docs/language/loan-analysis.md#held-out-sample-rack). */
#include <stdio.h>
#include <string.h>

static const unsigned char entry[] = {93, 6, 17, 39, 84, 108};

static int owner_matches(const struct holdfast_span_byte *owner,
                         const unsigned char *backing, const unsigned char *expected) {
    return owner->cursor == 1 && owner->base == 11 && owner->length == 4 &&
           owner->tag == 1 && owner->perm_read == 1 && owner->perm_write == 1 &&
           memcmp(backing, expected, sizeof(entry)) == 0;
}

static int run_case(unsigned i, unsigned j, int flag) {
    unsigned char backing[sizeof(entry)], expected[sizeof(entry)];
    memcpy(backing, entry, sizeof(entry));
    memcpy(expected, entry, sizeof(entry));
    struct holdfast_span_byte rack = {1, 11, 4, 1, 1, 1};
    if (i == j) {
        struct holdfast_result_Reading__bool result;
        SelectOrReset(backing, &result, &rack, i, flag);
        if (result.is_ok != flag || result.err != 0) return 1;
        const struct holdfast_span_byte *view = &result.ok.Bin;
        if (flag) {
            if (view->base != 11 + i || view->cursor != 1 + i || view->length != 1 ||
                !view->tag || !view->perm_read || view->perm_write ||
                holdfast_span_read(backing, view, 0) != entry[1 + i]) return 2;
        } else {
            if (view->tag || view->perm_read || view->perm_write) return 3;
            expected[1 + i] = 115;
        }
    } else {
        if (Sample(backing, &rack, i, j, flag) != entry[1 + i]) return 4;
        expected[1 + (flag ? i : j)] = 115;
    }
    if (!owner_matches(&rack, backing, expected)) return 5;
    ReuseBin(backing, &rack, i);
    expected[1 + i] = 222;
    return owner_matches(&rack, backing, expected) ? 0 : 6;
}

int main(void) {
    unsigned count = 0;
    for (unsigned i = 0; i < 4; ++i) {
        for (unsigned j = 0; j < 4; ++j) {
            for (int flag = 0; flag <= 1; ++flag) {
                int failure = run_case(i, j, flag);
                if (failure) return failure;
                ++count;
            }
        }
    }
    printf("%u cases\n", count);
    return 0;
}
