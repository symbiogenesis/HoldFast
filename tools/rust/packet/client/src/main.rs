// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
use holdfast_packet::{validate, Error};
use std::ops::Range;

// The application supplies whole-arena oracles. Each accepted case gives
// all eight expected work bytes independently of the returned slice.
fn check_packet(
    name: &str,
    destination: Range<usize>,
    packet_start: usize,
    packet_bytes: &[u8],
    expected: Result<([u8; 8], usize), Error>,
) {
    let mut arena = [0xcc; 32];
    let packet = packet_start..packet_start + packet_bytes.len();
    arena[packet.clone()].copy_from_slice(packet_bytes);
    let mut expected_arena = arena;
    let expected_payload_ptr = arena.as_ptr().wrapping_add(destination.start + 4);
    let result = validate(&mut arena, destination.clone(), packet);
    match expected {
        Ok((expected_destination, payload_len)) => {
            let view = result.expect(name);
            assert_eq!(view.as_ptr(), expected_payload_ptr, "{name}");
            assert_eq!(view, &expected_destination[4..4 + payload_len], "{name}");
            expected_arena[destination.start..destination.start + 8].copy_from_slice(&expected_destination);
            println!("{name} Ok {payload_len}");
        }
        Err(expected_error) => {
            assert_eq!(result, Err(expected_error), "{name}");
            let actual_error = result.unwrap_err();
            if actual_error != Error::FramingShort {
                expected_arena[destination.start..destination.start + 8].fill(0);
            }
            println!("{name} {actual_error:?} 0");
        }
    }
    assert_eq!(arena, expected_arena, "{name}");
    arena[destination.start] = 0x5e;
    assert_eq!(arena[destination.start], 0x5e);
}

fn main() {
    use Error::*;
    let empty_payload = [0x56, 0, 0x5a, 1];
    let two_byte_payload = [0x56, 2, 0x6b, 1, 0x11, 0x22, 0xde, 0xad];
    check_packet("short-destination", 1..8, 8, &empty_payload, Err(FramingShort));
    check_packet("short-packet", 1..11, 12, &[0x56, 0, 0x5a], Err(FramingShort));
    check_packet("overlap-left", 7..15, 0, &two_byte_payload, Err(FramingShort));
    check_packet("overlap-right", 0..8, 7, &two_byte_payload, Err(FramingShort));
    check_packet("same-span", 4..12, 4, &two_byte_payload, Err(FramingShort));
    check_packet("magic", 1..11, 16, &[0xff, 5, 0, 1], Err(BadMagicOrFlags));
    check_packet("flags", 2..13, 16, &[0x56, 0, 0x5a, 2], Err(BadMagicOrFlags));
    check_packet("excess", 1..11, 16, &[0x56, 5, 0, 1, 1, 2, 3, 4, 5], Err(LengthOutOfBounds));
    check_packet("truncated", 1..11, 16, &[0x56, 2, 0x6b, 1, 0x11], Err(LengthOutOfBounds));
    check_packet("checksum", 1..11, 16, &[0x56, 1, 0, 1, 0x23], Err(ChecksumRejected));
    check_packet("empty", 2..12, 12, &empty_payload, Ok(([0x56, 0, 0x5a, 1, 0, 0, 0, 0], 0)));
    check_packet("one", 5..14, 0, &[0x56, 1, 0x5a, 1, 1], Ok(([0x56, 1, 0x5a, 1, 1, 0, 0, 0], 1)));
    check_packet("two", 8..19, 0, &two_byte_payload, Ok(([0x56, 2, 0x6b, 1, 0x11, 0x22, 0, 0], 2)));
    check_packet("three", 0..8, 25, &[0x56, 3, 0x59, 1, 1, 2, 3], Ok(([0x56, 3, 0x59, 1, 1, 2, 3, 0], 3)));
    check_packet("full", 24..32, 8, &[0x56, 4, 0x1e, 1, 16, 32, 48, 64],
             Ok(([0x56, 4, 0x1e, 1, 16, 32, 48, 64], 4)));

    assert_eq!(validate(&mut [], 0..0, 0..0), Err(FramingShort));
    for invalid in [Range { start: 9, end: 8 }, 0..17, 17..17, 8..usize::MAX] {
        let mut arena = [0xcc; 16];
        assert_eq!(validate(&mut arena, invalid.clone(), 8..16), Err(InvalidRange));
        assert_eq!(validate(&mut arena, 0..8, invalid), Err(InvalidRange));
        assert_eq!(arena, [0xcc; 16]);
    }
    println!("empty arena and eight invalid ranges passed");
}
