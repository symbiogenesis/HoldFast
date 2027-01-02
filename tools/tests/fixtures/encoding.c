/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
#include <string.h>

static int values(void) {
    for (unsigned int n = 0; n < 65536; ++n) {
        struct holdfast_result_u8_conv converted;
        TryByte(&converted, n);
        if (converted.is_ok != (n <= 255)) return 1;
        if (converted.is_ok ? converted.ok != n : converted.err != HF_CONV_OUT_OF_RANGE) return 2;

        unsigned int x = n / 256, y = n % 256;
        struct holdfast_result_u8_arith sum;
        AddBytes(&sum, x, y);
        if (sum.is_ok != (x + y <= 255)) return 3;
        if (sum.is_ok ? sum.ok != x + y : sum.err != HF_ARITH_OVERFLOW) return 4;
    }
    return 0;
}

static int frames(void) {
    for (unsigned int raw = 0; raw < 65536; ++raw) {
        for (unsigned int header = 0; header < 256; ++header) {
            struct holdfast_result_u8__FrameError total;
            CheckFrameSize(&total, raw, header);
            if (raw > 255) {
                if (total.is_ok || total.err.tag != HF_TAG_FrameError_InvalidLength ||
                    total.err.data.InvalidLength.reason != HF_CONV_OUT_OF_RANGE) return 19;
            } else if (raw + header > 255) {
                if (total.is_ok || total.err.tag != HF_TAG_FrameError_FrameTooLarge ||
                    total.err.data.FrameTooLarge.reason != HF_ARITH_OVERFLOW) return 20;
            } else if (!total.is_ok || total.ok != raw + header) {
                return 21;
            }
        }
    }
    return 0;
}

static int wire(void) {
    struct holdfast_ReadResult16 value;
    for (unsigned long length = 0; length <= 3; ++length) {
        struct holdfast_span_byte buf = {
            .cursor = 1, .base = 1, .length = length, .tag = 1, .perm_read = 1, .perm_write = 1
        };
        unsigned char bytes[] = {67, 7, 8, 9, 42};
        if (length < 2) {
            ReadLittleEndian16(bytes, &value, &buf);
            if (value.tag != HF_TAG_ReadResult16_Truncated) return 5;
            ReadBigEndian16(bytes, &value, &buf);
            if (value.tag != HF_TAG_ReadResult16_Truncated) return 6;
            if (WriteBigEndian16(bytes, &buf, 0x1234) || WriteLittleEndian16(bytes, &buf, 0x1234)) return 7;
            if (SwapEndian16(bytes, &buf)) return 22;
            if (memcmp(bytes, (unsigned char[]){67, 7, 8, 9, 42}, sizeof bytes)) return 8;
        } else {
            for (unsigned int n = 0; n < 65536; ++n) {
                unsigned char hi = n / 256, lo = n % 256;
                const unsigned char le[] = {67, lo, hi, 9, 42}, be[] = {67, hi, lo, 9, 42};
                if (!WriteLittleEndian16(bytes, &buf, n) || memcmp(bytes, le, sizeof bytes)) return 9;
                ReadLittleEndian16(bytes, &value, &buf);
                if (value.tag != HF_TAG_ReadResult16_Decoded || value.data.Decoded.value != n ||
                    memcmp(bytes, le, sizeof bytes)) return 10;
                if (!WriteBigEndian16(bytes, &buf, value.data.Decoded.value) || memcmp(bytes, be, sizeof bytes)) return 11;
                ReadBigEndian16(bytes, &value, &buf);
                if (value.tag != HF_TAG_ReadResult16_Decoded || value.data.Decoded.value != n ||
                    memcmp(bytes, be, sizeof bytes)) return 12;
                if (!SwapEndian16(bytes, &buf) || memcmp(bytes, le, sizeof bytes)) return 23;
                if (!SwapEndian16(bytes, &buf) || memcmp(bytes, be, sizeof bytes)) return 24;
            }
        }
        if (buf.cursor != 1 || buf.base != 1 || buf.length != length ||
            !buf.tag || !buf.perm_read || !buf.perm_write) return 13;
    }
    return 0;
}

static int transcode(void) {
    for (unsigned long available = 0; available <= 3; ++available) {
        for (unsigned long space = 0; space <= 3; ++space) {
            struct holdfast_span_byte src = {1, 1, available, 1, 1, 0}, dst = {5, 5, space, 1, 1, 1};
            int fits = available >= 2 && space >= 2;
            for (unsigned int n = 0; n < (fits ? 65536u : 1u); ++n) {
                unsigned char hi = n / 256, lo = n % 256;
                unsigned char bytes[] = {67, lo, hi, 8, 9, 10, 11, 12, 42};
                unsigned char expected[] = {67, lo, hi, 8, 9, fits ? hi : 10, fits ? lo : 11, 12, 42};
                if (Transcode16Into(bytes, &src, &dst) != fits) return 17;
                if (memcmp(bytes, expected, sizeof bytes)) return 18;
            }
        }
    }
    return 0;
}

static int formatted(void) {
    for (unsigned int n = 0; n < 256; ++n) {
        char suffix[5];
        int digits = snprintf(suffix, sizeof suffix, "=%u", n);
        if (digits < 2 || digits > 4) return 14;
        for (int short_by = 0; short_by <= 1; ++short_by) {
            struct holdfast_text_builder before, after;
            unsigned long capacity = 2 + digits - short_by;
            holdfast_sync_tb_init(&before, capacity);
            memset(before.bytes, 0x55, sizeof before.bytes);
            before.bytes[0] = 0xc3;
            before.bytes[1] = 0xa9;
            before.written = 2;
            struct holdfast_text_builder want = before;
            AppendDecimalField(&after, &before, n);
            if (!before.fits || before.written != 2 || before.capacity != capacity ||
                memcmp(before.bytes, want.bytes, sizeof before.bytes)) return 15;
            if (!short_by) {
                memcpy(want.bytes + 2, suffix, digits);
                want.written += digits;
            }
            if (after.fits != !short_by || after.written != want.written || after.capacity != capacity ||
                memcmp(after.bytes, want.bytes, sizeof want.bytes)) return 16;
        }
    }
    return 0;
}

int main(void) {
    int status = values();
    if (!status) status = frames();
    if (!status) status = wire();
    if (!status) status = transcode();
    if (!status) status = formatted();
    if (status) return status;
    puts("encoding checks passed");
    return 0;
}
