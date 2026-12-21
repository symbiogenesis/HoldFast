// SPDX-License-Identifier: Apache-2.0

type Buffer = [u8; 8];
type Views<'a> = (&'a [u8; 2], &'a [u8; 4]);

fn select(buf: &Buffer, start: usize) -> Views<'_> {
    (buf.first_chunk().unwrap(), buf[start..].first_chunk().unwrap())
}

#[cfg(any(direct, overlap, early))]
fn write(buf: &mut Buffer, start: usize) -> u8 {
    let (left, right) = select(buf, start);
    #[cfg(direct)]
    { buf[2] = 19; } // write-gap
    #[cfg(overlap)]
    { buf[start] = 19; } // write-live
    let first = left[0];
    #[cfg(early)]
    { buf[0] = 20; } // write-released
    first ^ right[0]
}

#[cfg(not(any(direct, overlap, early)))]
fn write(buf: &mut Buffer, start: usize, reverse: bool) -> u8 {
    let (prefix, suffix) = buf.split_at_mut(start);
    let (left, gap) = prefix.split_at_mut(2);
    let right = &mut suffix[..4];
    let a_view = left.first_chunk::<2>().unwrap();
    let b_view = right.first_chunk::<4>().unwrap();
    gap[0] = 19;
    let (a, b);
    if reverse {
        b = b_view[0];
        right[0] = 21;
        a = a_view[0];
        left[0] = 20;
    } else {
        a = a_view[0];
        left[0] = 20;
        b = b_view[0];
        right[0] = 21;
    }
    a ^ b
}

#[cfg(not(any(direct, overlap, early)))]
#[test]
fn expected_observations() {
    assert_eq!(std::mem::size_of::<Views>(), 2 * std::mem::size_of::<usize>());
    let original = [1, 2, 3, 4, 5, 6, 7, 8];
    for start in [3, 4] {
        let (left, right) = select(&original, start);
        for reverse in [false, true] {
            let mut buf = original;
            assert_eq!(write(&mut buf, start, reverse), left[0] ^ right[0]);
            let mut expected = original;
            expected[2] = 19;
            expected[0] = 20;
            expected[start] = 21;
            assert_eq!(buf, expected);
            buf.fill(0);
            assert_eq!(buf, [0; 8]);
        }
    }
}
