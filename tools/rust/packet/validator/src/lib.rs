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
    read: c_int,
    write: c_int,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct Success {
    copied: c_ulong,
    view: Span,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct Outcome {
    is_ok: c_int,
    err: c_int,
    ok: Success,
}

unsafe extern "C" {
    fn __holdfast_packet_raw_entry(arena: *mut u8, out: *mut Outcome, dst: *mut Span, pkt: *mut Span);
}

// Compare both sides with the same frozen [C ABI](../abi.c).
const _: unsafe extern "C" fn(*mut u8, *mut Outcome, *mut Span, *mut Span) =
    __holdfast_packet_raw_entry;
const _: () = {
    assert!(size_of::<Span>() == 40 && align_of::<Span>() == 8);
    assert!(offset_of!(Span, cursor) == 0 && offset_of!(Span, base) == 8);
    assert!(offset_of!(Span, length) == 16 && offset_of!(Span, tag) == 24);
    assert!(offset_of!(Span, read) == 28 && offset_of!(Span, write) == 32);
    assert!(size_of::<Success>() == 48 && align_of::<Success>() == 8);
    assert!(offset_of!(Success, copied) == 0 && offset_of!(Success, view) == 8);
    assert!(size_of::<Outcome>() == 56 && align_of::<Outcome>() == 8);
    assert!(offset_of!(Outcome, is_ok) == 0 && offset_of!(Outcome, err) == 4);
    assert!(offset_of!(Outcome, ok) == 8);
};

fn descriptor(range: &Range<usize>, size: usize, writable: bool) -> Result<Span, Error> {
    let length = range.end.checked_sub(range.start).ok_or(Error::InvalidRange)?;
    if range.end > size {
        return Err(Error::InvalidRange);
    }
    let word = |n| c_ulong::try_from(n).map_err(|_| Error::InvalidRange);
    word(range.end)?;
    let base = word(range.start)?;
    Ok(Span { cursor: base, base, length: word(length)?, tag: 1, read: 1, write: writable.into() })
}

fn decode<'a>(arena: &'a [u8], dst: Range<usize>, pkt: Range<usize>, out: Outcome)
    -> Result<&'a [u8], Error>
{
    use Error::*;
    let view = out.ok.view;
    let framed = dst.len() >= 8 && pkt.len() >= 4 && (dst.end <= pkt.start || pkt.end <= dst.start);
    if out.is_ok == 0 {
        let invalidated = Span { tag: 0, read: 0, ..descriptor(&dst, arena.len(), false)? };
        if out.ok.copied != 0 || view != invalidated || framed == (out.err == 1) {
            return Err(InvalidResult);
        }
        return Err(match out.err {
            1 => FramingShort,
            2 => BadMagicOrFlags,
            3 => LengthOutOfBounds,
            4 => ChecksumRejected,
            _ => InvalidResult,
        });
    }
    if out.is_ok != 1 || out.err != 0 || !framed {
        return Err(InvalidResult);
    }
    let count = usize::from(arena[pkt.start + 1]);
    if count > 4 || pkt.len() < 4 + count || out.ok.copied != count as c_ulong {
        return Err(InvalidResult);
    }
    let payload = dst.start + 4..dst.start + 4 + count;
    if view != descriptor(&payload, arena.len(), false)? {
        return Err(InvalidResult);
    }
    arena.get(payload).ok_or(InvalidResult)
}

fn call(arena: &mut [u8], dst: &Range<usize>, pkt: &Range<usize>) -> Result<Outcome, Error> {
    let mut destination = descriptor(dst, arena.len(), true)?;
    let mut packet = descriptor(pkt, arena.len(), false)?;
    let mut result = Outcome::default();
    // A zero-length Rust slice may use a dangling pointer. Give C live
    // storage even for that FramingShort path. Both extents remain empty.
    let mut empty = 0_u8;
    let backing = if arena.is_empty() { &mut empty } else { arena.as_mut_ptr() };
    // SAFETY: The three initialized locals are disjoint from each other and
    // from the one exclusively borrowed allocation. Both extents fit. The
    // pinned C entry compares offsets before access, guards each extent, and
    // never retains pointers, calls back or unwinds. We rely on that code and
    // its compiler for memory safety. Decoding cannot repair a foreign write.
    unsafe {
        __holdfast_packet_raw_entry(backing, &mut result, &mut destination, &mut packet);
    }
    Ok(result)
}

/// Validate two ranges of one initialized arena. The returned slice borrows
/// the arena exclusively from the caller until its last use, including when empty.
pub fn validate(arena: &mut [u8], dst: Range<usize>, pkt: Range<usize>) -> Result<&[u8], Error> {
    let result = call(arena, &dst, &pkt)?;
    decode(arena, dst, pkt, result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn corrupt_metadata() {
        let mut arena = [0; 16];
        arena[9] = 2;
        let check = |out| decode(&arena, 0..8, 8..14, out);
        let mut out = Outcome {
            is_ok: 1,
            err: 0,
            ok: Success { copied: 2, view: descriptor(&(4..6), 16, false).unwrap() },
        };
        assert_eq!(check(out).unwrap(), &[0, 0]);
        let mut refusals = 0;
        macro_rules! reject {
            ($($field:ident).+, $bad:expr) => {{
                let mut corrupt = out;
                corrupt.$($field).+ = $bad;
                assert_eq!(check(corrupt), Err(Error::InvalidResult));
                refusals += 1;
            }};
        }
        reject!(is_ok, -1);
        reject!(err, 1);
        reject!(ok.copied, 1);
        reject!(ok.view.cursor, c_ulong::MAX);
        reject!(ok.view.base, 8);
        reject!(ok.view.length, c_ulong::MAX);
        reject!(ok.view.tag, 2);
        reject!(ok.view.read, 0);
        reject!(ok.view.write, 1);
        out.ok.copied = 1;
        out.ok.view.length = 1;
        assert_eq!(check(out), Err(Error::InvalidResult));
        refusals += 1;

        out = Outcome { is_ok: 0, err: 4, ..Outcome::default() };
        out.ok.view.length = 8;
        assert_eq!(check(out), Err(Error::ChecksumRejected));
        reject!(err, 0);
        reject!(err, 1);
        reject!(err, 5);
        reject!(ok.copied, 1);
        reject!(ok.view.cursor, 4);
        reject!(ok.view.base, 4);
        reject!(ok.view.length, 0);
        reject!(ok.view.tag, 1);
        reject!(ok.view.read, 1);
        reject!(ok.view.write, 1);
        assert_eq!(refusals, 20);
    }
}
