// SPDX-License-Identifier: Apache-2.0

trait MutLendingIterator {
    type Item<'next>
    where
        Self: 'next;

    fn next_mut(&mut self) -> Self::Item<'_>;
}

#[derive(Debug, PartialEq, Eq)]
struct PairCursor(u8, u8, u8);

impl MutLendingIterator for PairCursor {
    type Item<'next> = &'next mut u8;

    fn next_mut(&mut self) -> Self::Item<'_> {
        if self.2 == 0 {
            self.2 = 1;
            &mut self.0
        } else {
            &mut self.1
        }
    }
}

fn rewrite_pair(cursor: &mut PairCursor, first_value: u8, second_value: u8) {
    let first = cursor.next_mut();
    *first = first_value;
    let second = cursor.next_mut();
    *second = second_value;
}

#[cfg(retained_item)]
fn rewrite_with_retained_item(cursor: &mut PairCursor, first_value: u8, second_value: u8) {
    let first = cursor.next_mut();
    let second = cursor.next_mut(); // next-with-live-item
    *first = first_value;
    *second = second_value;
}

#[test]
fn expected_observations() {
    for (mut cursor, first, second, expected) in [
        (PairCursor(10, 20, 0), 77, 91, PairCursor(77, 91, 1)),
        (PairCursor(10, 20, 1), 77, 91, PairCursor(10, 91, 1)),
        (PairCursor(255, 0, 255), 0, 255, PairCursor(255, 255, 255)),
    ] {
        rewrite_pair(&mut cursor, first, second);
        assert_eq!(cursor, expected);
    }
}
