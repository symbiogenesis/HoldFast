/* SPDX-License-Identifier: Apache-2.0 */

int main(void)
{
    holdfast_expect("wire-wrap", RingOccupancy(2u, 254u) == 4u && SlotIndex(255u) == 63u);
    holdfast_expect("payload-limits", PayloadLimit(3u) == 64ul && PayloadLimit(4u) == 0ul);
    holdfast_expect("view-bounds", ViewValid(2u, 254u) && !ViewValid(65u, 0u));

    enum { meta_bytes = 1024, stage_bytes = 64 * 4096, source = meta_bytes + stage_bytes, destination = source + 3 };
    static unsigned char backing[destination + 4] = {
        [source] = 0x12, [source + 1] = 0x34, [source + 2] = 0x56,
        [destination] = 0x61, [destination + 1] = 0x62, [destination + 2] = 0x63, [destination + 3] = 0xa5,
    };
    struct holdfast_RingHeader ring = {0};
    struct holdfast_span_byte meta = {0, 0, meta_bytes, 1, 1, 1};
    struct holdfast_span_byte staging = {meta_bytes, meta_bytes, stage_bytes, 1, 1, 1};
    struct holdfast_span_byte input = {source, source, 3, 1, 1, 0};
    struct holdfast_span_byte output = {destination, destination, 4, 1, 1, 1};
    unsigned int signal = 99u;
    holdfast_expect("zero-generation-refused", !InitGeneration(&ring, 0u)
        && ring.Generation == 0u && ring.Produced == 0u && ring.Consumed == 0u);
    holdfast_expect("submitted", InitGeneration(&ring, 1u)
        && Submit(backing, &ring, &meta, &staging, 1u, 7u, 0u, &input, 3ul, 3ul, &signal)
        && signal == 0u);
    holdfast_expect("busy-renewal-refused", !InitGeneration(&ring, 2u)
        && ring.Generation == 1u && ring.Produced == 1u && ring.Consumed == 0u);
    backing[source] = 0xff;
    unsigned long length = 99ul;
    unsigned int request = 99u;
    holdfast_expect("short-buffer-refused",
        !Take(backing, &ring, &meta, &staging, &output, 2ul, &length, &request));
    holdfast_expect("refusal-preserved-outputs", length == 99ul && request == 99u
        && backing[destination] == 0x61 && backing[destination + 1] == 0x62
        && backing[destination + 2] == 0x63 && backing[destination + 3] == 0xa5);
    holdfast_expect("retry-succeeded",
        Take(backing, &ring, &meta, &staging, &output, 4ul, &length, &request)
        && length == 3ul && request == 7u);
    holdfast_expect("staged-snapshot-delivered", backing[destination] == 0x12
        && backing[destination + 1] == 0x34 && backing[destination + 2] == 0x56
        && backing[source] == 0xff);
    holdfast_expect("destination-suffix-preserved", backing[destination + 3] == 0xa5);
    holdfast_expect("drained-renewal-succeeded", InitGeneration(&ring, 2u)
        && ring.Generation == 2u && ring.Produced == 1u && ring.Consumed == 1u);
    return 0;
}
