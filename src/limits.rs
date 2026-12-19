//! Small, exact decision rules used by the engine and checked with Kani.
pub const BYTES: usize = 65536;
pub const STATES: usize = 4096;
pub const LIST: usize = 256;
pub const BATCH: usize = 32;

pub fn volume(previous: usize, n: usize) -> Option<usize> {
    let factor = n.max(1);
    if previous > STATES || factor > STATES || previous * factor > STATES {
        None
    } else {
        Some(previous * factor)
    }
}
pub fn flush(len: usize, used: usize, size: usize) -> bool {
    len >= BATCH || used > STATES || size > STATES - used
}
pub fn endpoint(min: bool, negative: bool) -> bool {
    min != negative
}

/// Pick the cheaper reachable branch. Ties go to the false branch.
pub fn choose_high<T: Ord>(low: Option<&T>, high: Option<&T>) -> bool {
    high.is_some_and(|h| low.is_none_or(|l| h < l))
}

#[cfg(kani)]
mod proofs {
    use super::*;
    #[kani::proof]
    fn optimal_branch() {
        let (low, high): (Option<i16>, Option<i16>) = kani::any();
        let take = choose_high(low.as_ref(), high.as_ref());
        let chosen = if take { high } else { low };
        assert_eq!(chosen.is_none(), low.is_none() && high.is_none());
        if let Some(x) = chosen {
            if let Some(l) = low {
                assert!(x <= l);
            }
            if let Some(h) = high {
                assert!(x <= h);
            }
        }
        if low == high {
            assert!(!take);
        }
    }

    #[kani::proof]
    fn product_limit() {
        let a: usize = kani::any();
        let b: usize = kani::any();
        let result = volume(a, b);
        if a > STATES || b > STATES {
            assert!(result.is_none());
            return;
        }
        let exact = a * b.max(1);
        assert!(result.is_some() == (exact <= STATES));
        if let Some(size) = result {
            assert!(size == exact);
        }
    }

    #[kani::proof]
    fn batch_limit() {
        let (len, used, size): (usize, usize, usize) = kani::any();
        assert!(
            flush(len, used, size)
                == (len >= BATCH || used as u128 + size as u128 > STATES as u128)
        );
    }

    #[kani::proof]
    fn objective_direction() {
        let (min, a, lo, x, hi): (bool, i8, i8, i8, i8) = kani::any();
        kani::assume(lo <= x && x <= hi);
        let selected = if endpoint(min, a < 0) { lo } else { hi };
        let cost = |v: i8| i16::from(a) * i16::from(v);
        assert!(if min {
            cost(selected) <= cost(x)
        } else {
            cost(selected) >= cost(x)
        });
    }
}
