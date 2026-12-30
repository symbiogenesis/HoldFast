/* SPDX-License-Identifier: Apache-2.0 */
/* Native controls for the [ordered UTF-8 summaries](utf8_scan.py). */
static int check_splits(const unsigned char *bytes, unsigned long len) {
    holdfast_utf8_summary whole = holdfast_utf8_summarize(bytes, len);
    if (holdfast_utf8_finish(whole) != holdfast_utf8_valid(bytes, len)) return 0;
    for (unsigned long i = 0; i <= len; ++i) {
        holdfast_utf8_summary left = holdfast_utf8_summarize(bytes, i);
        holdfast_utf8_summary right = holdfast_utf8_summarize(bytes + i, len - i);
        if (holdfast_utf8_join(left, right) != whole) return 0;
    }
    return 1;
}

static unsigned long check_utf8_splits(void) {
    const unsigned char classes[] = {65, 128, 144, 160, 255, 195, 224, 226, 237, 240, 241, 244};
    const unsigned char text[] = {0, 194, 128, 224, 160, 128, 237, 159, 191, 240, 144, 128, 128, 244, 143, 191, 191};
    unsigned char bytes[257];
    unsigned long splits = 0, count = 1;
    if (holdfast_utf8_summarize(NULL, 0) != HF_UTF8_EMPTY) return 0;
    for (unsigned int i = HF_UTF8_COUNT; i < 256; ++i) {
        if (holdfast_utf8_finish(i) || holdfast_utf8_join(i, HF_UTF8_EMPTY) != HF_UTF8_REJECT ||
            holdfast_utf8_join(HF_UTF8_EMPTY, i) != HF_UTF8_REJECT) return 0;
    }
    for (unsigned long len = 0; len <= 5; ++len) {
        for (unsigned long i = 0; i < count; ++i) {
            unsigned long code = i;
            for (unsigned long j = 0; j < len; ++j) {
                bytes[j] = classes[code % sizeof classes];
                code /= sizeof classes;
            }
            if (!check_splits(bytes, len)) return 0;
            splits += len + 1;
        }
        count *= sizeof classes;
    }
    /* Vary the four range boundaries, remainder, incoming state and position of a bad byte. */
    for (unsigned long i = 0; i < sizeof bytes; ++i) bytes[i] = text[i % sizeof text];
    for (unsigned long start = 0; start < sizeof text; ++start) {
        for (unsigned long len = 60; len < 80; ++len) {
            if (!check_splits(bytes + start, len)) return 0;
        }
    }
    for (unsigned long i = 0; i < sizeof bytes; ++i) {
        unsigned char saved = bytes[i];
        bytes[i] = 255;
        if (!check_splits(bytes, sizeof bytes)) return 0;
        bytes[i] = saved;
    }
    return splits;
}

static void check_utf8_scan(void) {
    printf("utf8.scan %lu\n", check_utf8_splits());
}
