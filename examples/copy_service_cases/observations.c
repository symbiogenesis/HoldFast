/* SPDX-License-Identifier: Apache-2.0 */

int main(void)
{
    if (RingOccupancy(2u, 254u) != 4u || SlotIndex(255u) != 63u) {
        return 1;
    }
    if (PayloadLimit(3u) != 64ul || PayloadLimit(4u) != 0ul) {
        return 2;
    }
    if (!ViewValid(2u, 254u) || ViewValid(65u, 0u)) {
        return 3;
    }

    enum { meta_bytes = 1024, stage_bytes = 64 * 4096, source = meta_bytes + stage_bytes, destination = source + 3 };
    static unsigned char backing[destination + 4] = {
        [source] = 0x12, [source + 1] = 0x34, [source + 2] = 0x56, [destination + 3] = 0xa5,
    };
    struct holdfast_RingHeader ring = {0};
    struct holdfast_span_byte meta = {0, 0, meta_bytes, 1, 1, 1};
    struct holdfast_span_byte staging = {meta_bytes, meta_bytes, stage_bytes, 1, 1, 1};
    struct holdfast_span_byte input = {source, source, 3, 1, 1, 0};
    struct holdfast_span_byte output = {destination, destination, 4, 1, 1, 1};
    unsigned int signal = 99u;
    if (!InitGeneration(&ring, 1u)
        || !Submit(backing, &ring, &meta, &staging, 1u, 7u, 0u, &input, 3ul, 3ul, &signal)
        || signal != 0u) {
        return 4;
    }
    backing[source] = 0xff;
    unsigned long length = 99ul;
    unsigned int request = 99u;
    if (Take(backing, &ring, &meta, &staging, &output, 2ul, &length, &request)
        || length != 99ul || request != 99u || backing[destination] != 0) {
        return 5;
    }
    if (!Take(backing, &ring, &meta, &staging, &output, 4ul, &length, &request)
        || length != 3ul || request != 7u || backing[destination] != 0x12
        || backing[destination + 1] != 0x34 || backing[destination + 2] != 0x56
        || backing[destination + 3] != 0xa5 || backing[source] != 0xff) {
        return 6;
    }
    return 0;
}
