// SPDX-License-Identifier: Apache-2.0

type Rack = [u8; 4];
const INITIAL: Rack = [6, 17, 39, 84];

fn sample(rack: &mut Rack, i: usize, j: usize, peek: bool) -> u8 {
    let selected = &rack[i];
    if peek {
        #[cfg(late_peek)]
        {
            rack[i] = 115; // late-peek
            return *selected;
        }
        #[cfg(not(late_peek))]
        {
            let original = *selected;
            rack[i] = 115;
            return original;
        }
    }
    #[cfg(rotate)]
    {
        rack[j] = 115; // rotate
        *selected
    }
    #[cfg(rotate_overlap)]
    {
        rack[i] = 115; // rotate-overlap
        *selected
    }
    #[cfg(not(any(rotate, rotate_overlap)))]
    {
        let [read, write] = rack.get_disjoint_mut([i, j]).unwrap();
        *write = 115;
        *read
    }
}

fn select(rack: &mut Rack, i: usize, keep: bool) -> Option<&u8> {
    #[cfg(conditional)]
    let selected = &rack[i];
    if keep {
        #[cfg(not(conditional))]
        let selected = &rack[i];
        #[cfg(stale_result)]
        {
            rack[i] = 115; // stale-result
        }
        return Some(selected);
    }
    rack[i] = 115; // reset
    None
}

struct Cursor {
    bins: Rack,
    started: bool,
}

trait Lender {
    type Item<'next> where Self: 'next;
    fn lend(&mut self) -> Self::Item<'_>;
}

impl Lender for Cursor {
    type Item<'next> = &'next mut u8;

    fn lend(&mut self) -> Self::Item<'_> {
        if self.started {
            &mut self.bins[2]
        } else {
            self.started = true;
            &mut self.bins[1]
        }
    }
}

fn pair(cursor: &mut Cursor, limit: u8, duplicate: bool) -> Option<u8> {
    if limit == 1 {
        return None;
    }
    let first = cursor.lend();
    let saved = *first;
    if limit == 2 {
        return None;
    }
    let second = cursor.lend(); // second-grant
    #[cfg(live_owner)]
    {
        cursor.bins[2] = 115; // live-owner
    }
    #[cfg(retained_item)]
    let prior = *first;
    #[cfg(not(retained_item))]
    let prior = *second;
    if duplicate {
        *second = saved;
    }
    Some(prior)
}

fn check_owner(actual: &mut Rack, target: Option<usize>, reuse: usize) {
    let mut expected = INITIAL;
    if let Some(k) = target {
        expected[k] = 115;
    }
    assert_eq!(*actual, expected);
    actual[reuse] = 222;
    expected[reuse] = 222;
    assert_eq!(*actual, expected);
}

#[test]
fn expected_observations() {
    for flag in [false, true] {
        for i in 0..4 {
            for j in 0..4 {
                if i != j {
                    let mut bins = INITIAL;
                    assert_eq!(sample(&mut bins, i, j, flag), INITIAL[i]);
                    check_owner(&mut bins, Some(if flag { i } else { j }), i);
                }
            }
            let mut bins = INITIAL;
            let view = select(&mut bins, i, flag);
            assert_eq!(view.copied(), flag.then_some(INITIAL[i]));
            check_owner(&mut bins, (!flag).then_some(i), i);
        }
        for limit in 1..=3 {
            let mut cursor = Cursor { bins: INITIAL, started: false };
            assert_eq!(pair(&mut cursor, limit, flag), (limit == 3).then_some(39));
            assert_eq!(cursor.started, limit > 1);
            let expected = if limit == 3 && flag { [6, 17, 17, 84] } else { INITIAL };
            assert_eq!(cursor.bins, expected);
            cursor.bins[2] = 222;
            assert_eq!(cursor.bins, [6, 17, 222, 84]);
        }
    }
}
