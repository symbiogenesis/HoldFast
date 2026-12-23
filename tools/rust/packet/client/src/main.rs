// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
use holdfast_packet::{validate, Error};
use std::ops::Range;

// The application supplies whole-arena oracles. Each accepted case gives
// all eight expected work bytes independently of the returned slice.
fn exercise(
    name: &str,
    dst: Range<usize>,
    start: usize,
    input: &[u8],
    expected: Result<([u8; 8], usize), Error>,
) {
    let mut arena = [0xcc; 32];
    let packet = start..start + input.len();
    arena[packet.clone()].copy_from_slice(input);
    let mut after = arena;
    let payload = arena.as_ptr().wrapping_add(dst.start + 4);
    let result = validate(&mut arena, dst.clone(), packet);
    match expected {
        Ok((work, n)) => {
            let view = result.expect(name);
            assert_eq!(view.as_ptr(), payload, "{name}");
            assert_eq!(view, &work[4..4 + n], "{name}");
            after[dst.start..dst.start + 8].copy_from_slice(&work);
            println!("{name} Ok {n}");
        }
        Err(error) => {
            assert_eq!(result, Err(error), "{name}");
            let why = result.unwrap_err();
            if why != Error::FramingShort {
                after[dst.start..dst.start + 8].fill(0);
            }
            println!("{name} {why:?} 0");
        }
    }
    assert_eq!(arena, after, "{name}");
    arena[dst.start] = 0x5e;
    assert_eq!(arena[dst.start], 0x5e);
}

fn main() {
    use Error::*;
    let empty = [0x56, 0, 0x5a, 1];
    let two = [0x56, 2, 0x6b, 1, 0x11, 0x22, 0xde, 0xad];
    exercise("short-destination", 1..8, 8, &empty, Err(FramingShort));
    exercise("short-packet", 1..11, 12, &[0x56, 0, 0x5a], Err(FramingShort));
    exercise("overlap-left", 7..15, 0, &two, Err(FramingShort));
    exercise("overlap-right", 0..8, 7, &two, Err(FramingShort));
    exercise("same-span", 4..12, 4, &two, Err(FramingShort));
    exercise("magic", 1..11, 16, &[0xff, 5, 0, 1], Err(BadMagicOrFlags));
    exercise("flags", 2..13, 16, &[0x56, 0, 0x5a, 2], Err(BadMagicOrFlags));
    exercise("excess", 1..11, 16, &[0x56, 5, 0, 1, 1, 2, 3, 4, 5], Err(LengthOutOfBounds));
    exercise("truncated", 1..11, 16, &[0x56, 2, 0x6b, 1, 0x11], Err(LengthOutOfBounds));
    exercise("checksum", 1..11, 16, &[0x56, 1, 0, 1, 0x23], Err(ChecksumRejected));
    exercise("empty", 2..12, 12, &empty, Ok(([0x56, 0, 0x5a, 1, 0, 0, 0, 0], 0)));
    exercise("one", 5..14, 0, &[0x56, 1, 0x5a, 1, 1], Ok(([0x56, 1, 0x5a, 1, 1, 0, 0, 0], 1)));
    exercise("two", 8..19, 0, &two, Ok(([0x56, 2, 0x6b, 1, 0x11, 0x22, 0, 0], 2)));
    exercise("three", 0..8, 25, &[0x56, 3, 0x59, 1, 1, 2, 3], Ok(([0x56, 3, 0x59, 1, 1, 2, 3, 0], 3)));
    exercise("full", 24..32, 8, &[0x56, 4, 0x1e, 1, 16, 32, 48, 64],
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
