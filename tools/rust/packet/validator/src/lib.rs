// SPDX-License-Identifier: Apache-2.0
//! Safe client of the [packet entry](../../../../../docs/language/first-release.md#foreign-entry).
use std::ffi::{c_int, c_ulong};
use std::mem::{align_of, offset_of, size_of};
use std::ops::Range;

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    InvalidRange,
    InvalidResult,
    FramingShort,
    BadMagicOrFlags,
    LengthOutOfBounds,
    ChecksumRejected,
}

// Foreign data contains only integers. No bit pattern can manufacture a
// reference, bool, Rust enum or lifetime.
#[repr(C)]
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Span {
    cursor: c_ulong,
    base: c_ulong,
    length: c_ulong,
    tag: c_int,
    perm_read: c_int,
    perm_write: c_int,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct Success {
    copied_bytes: c_ulong,
    payload_view: Span,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct Outcome {
    is_ok: c_int,
    err: c_int,
    ok: Success,
}

unsafe extern "C" {
    fn __holdfast_packet_raw_entry(arena: *mut u8, outcome: *mut Outcome, destination: *mut Span, packet: *mut Span);
}

// Compare both sides with the same frozen [C ABI](../abi.c).
const _: unsafe extern "C" fn(*mut u8, *mut Outcome, *mut Span, *mut Span) =
    __holdfast_packet_raw_entry;
const _: () = {
    assert!(size_of::<Span>() == 40 && align_of::<Span>() == 8);
    assert!(offset_of!(Span, cursor) == 0 && offset_of!(Span, base) == 8);
    assert!(offset_of!(Span, length) == 16 && offset_of!(Span, tag) == 24);
    assert!(offset_of!(Span, perm_read) == 28 && offset_of!(Span, perm_write) == 32);
    assert!(size_of::<Success>() == 48 && align_of::<Success>() == 8);
    assert!(offset_of!(Success, copied_bytes) == 0 && offset_of!(Success, payload_view) == 8);
    assert!(size_of::<Outcome>() == 56 && align_of::<Outcome>() == 8);
    assert!(offset_of!(Outcome, is_ok) == 0 && offset_of!(Outcome, err) == 4);
    assert!(offset_of!(Outcome, ok) == 8);
};

fn span_descriptor(range: &Range<usize>, arena_len: usize, writable: bool) -> Result<Span, Error> {
    let length = range.end.checked_sub(range.start).ok_or(Error::InvalidRange)?;
    if range.end > arena_len {
        return Err(Error::InvalidRange);
    }
    let to_c_ulong = |value| c_ulong::try_from(value).map_err(|_| Error::InvalidRange);
    to_c_ulong(range.end)?;
    let base = to_c_ulong(range.start)?;
    Ok(Span { cursor: base, base, length: to_c_ulong(length)?, tag: 1, perm_read: 1, perm_write: writable.into() })
}

fn decode_outcome<'a>(
    arena: &'a [u8],
    destination_range: Range<usize>,
    packet_range: Range<usize>,
    outcome: Outcome,
) -> Result<&'a [u8], Error> {
    use Error::*;
    let payload_view = outcome.ok.payload_view;
    let framing_valid = destination_range.len() >= 8 && packet_range.len() >= 4
        && (destination_range.end <= packet_range.start || packet_range.end <= destination_range.start);
    if outcome.is_ok == 0 {
        let invalid_view = Span { tag: 0, perm_read: 0, ..span_descriptor(&destination_range, arena.len(), false)? };
        if outcome.ok.copied_bytes != 0 || payload_view != invalid_view || framing_valid == (outcome.err == 1) {
            return Err(InvalidResult);
        }
        return Err(match outcome.err {
            1 => FramingShort,
            2 => BadMagicOrFlags,
            3 => LengthOutOfBounds,
            4 => ChecksumRejected,
            _ => InvalidResult,
        });
    }
    if outcome.is_ok != 1 || outcome.err != 0 || !framing_valid {
        return Err(InvalidResult);
    }
    let payload_len = usize::from(arena[packet_range.start + 1]);
    if payload_len > 4 || packet_range.len() < 4 + payload_len || outcome.ok.copied_bytes != payload_len as c_ulong {
        return Err(InvalidResult);
    }
    let payload_range = destination_range.start + 4..destination_range.start + 4 + payload_len;
    if payload_view != span_descriptor(&payload_range, arena.len(), false)? {
        return Err(InvalidResult);
    }
    arena.get(payload_range).ok_or(InvalidResult)
}

fn call_validator(
    arena: &mut [u8],
    destination_range: &Range<usize>,
    packet_range: &Range<usize>,
) -> Result<Outcome, Error> {
    let mut destination = span_descriptor(destination_range, arena.len(), true)?;
    let mut packet = span_descriptor(packet_range, arena.len(), false)?;
    let mut result = Outcome::default();
    // A zero-length Rust slice may use a dangling pointer. Give C live
    // storage even for that FramingShort path. Both extents remain empty.
    let mut empty_buffer = 0_u8;
    let arena_ptr = if arena.is_empty() { &mut empty_buffer } else { arena.as_mut_ptr() };
    // SAFETY: The three initialized locals are disjoint from each other and
    // from the one exclusively borrowed allocation. Both extents fit. The
    // pinned C entry compares offsets before access, guards each extent, and
    // never retains pointers, calls back or unwinds. We rely on that code and
    // its compiler for memory safety. Decoding cannot repair a foreign write.
    unsafe {
        __holdfast_packet_raw_entry(arena_ptr, &mut result, &mut destination, &mut packet);
    }
    Ok(result)
}

/// Validate two ranges of one initialized arena. The returned slice borrows
/// the arena exclusively from the caller until its last use, including when empty.
pub fn validate(
    arena: &mut [u8],
    destination_range: Range<usize>,
    packet_range: Range<usize>,
) -> Result<&[u8], Error> {
    let result = call_validator(arena, &destination_range, &packet_range)?;
    decode_outcome(arena, destination_range, packet_range, result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn corrupt_metadata() {
        let mut arena = [0; 16];
        arena[9] = 2;
        let decode_test_outcome = |outcome| decode_outcome(&arena, 0..8, 8..14, outcome);
        let mut outcome = Outcome {
            is_ok: 1,
            err: 0,
            ok: Success { copied_bytes: 2, payload_view: span_descriptor(&(4..6), 16, false).unwrap() },
        };
        assert_eq!(decode_test_outcome(outcome).unwrap(), &[0, 0]);
        let mut refusal_count = 0;
        macro_rules! reject {
            ($($field:ident).+, $bad:expr) => {{
                let mut corrupt = outcome;
                corrupt.$($field).+ = $bad;
                assert_eq!(decode_test_outcome(corrupt), Err(Error::InvalidResult));
                refusal_count += 1;
            }};
        }
        reject!(is_ok, -1);
        reject!(err, 1);
        reject!(ok.copied_bytes, 1);
        reject!(ok.payload_view.cursor, c_ulong::MAX);
        reject!(ok.payload_view.base, 8);
        reject!(ok.payload_view.length, c_ulong::MAX);
        reject!(ok.payload_view.tag, 2);
        reject!(ok.payload_view.perm_read, 0);
        reject!(ok.payload_view.perm_write, 1);
        outcome.ok.copied_bytes = 1;
        outcome.ok.payload_view.length = 1;
        assert_eq!(decode_test_outcome(outcome), Err(Error::InvalidResult));
        refusal_count += 1;

        outcome = Outcome { is_ok: 0, err: 4, ..Outcome::default() };
        outcome.ok.payload_view.length = 8;
        assert_eq!(decode_test_outcome(outcome), Err(Error::ChecksumRejected));
        reject!(err, 0);
        reject!(err, 1);
        reject!(err, 5);
        reject!(ok.copied_bytes, 1);
        reject!(ok.payload_view.cursor, 4);
        reject!(ok.payload_view.base, 4);
        reject!(ok.payload_view.length, 0);
        reject!(ok.payload_view.tag, 1);
        reject!(ok.payload_view.perm_read, 1);
        reject!(ok.payload_view.perm_write, 1);
        assert_eq!(refusal_count, 20);
    }
}
