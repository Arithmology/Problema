//! Small, exact decision rules used by the engine and checked with Kani.
pub const BYTES: usize = 65536;
pub const STATES: usize = 4096;
pub const LIST: usize = 256;
pub const BATCH: usize = 32;

/// Check a nonempty repeated block before expanding it, including prior stages.
pub fn fits_history(used: usize, len: usize, count: usize) -> bool {
    used < STATES
        && len > 0
        && len <= STATES
        && count > 0
        && count <= STATES
        && used + len * count <= STATES
}

/// Split only when the endpoint stride changes the residue of an odd inverse.
/// Inputs are the multiplier and the stride reduced modulo that multiplier.
pub fn inverse_factor(mul: u32, residue: u32) -> u32 {
    if residue == 0 { 1 } else { mul }
}

/// A two-step descent handles all starts above one except 3 modulo 4.
/// Check that this last case has the low bits required by the link.
pub fn lift_parity(steps: u32, bits: u32) -> bool {
    steps <= 2 && bits < 4 && (bits + 1).is_multiple_of(1 << steps)
}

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

/// Row-major position of a member after both axes have been checked.
pub fn cell(row: usize, column: usize, width: usize) -> usize {
    row * width + column
}

/// Update the predicates for zero and exactly one selected cell.
/// The compiler supplies a gate builder. The harness supplies Boolean choice.
pub fn prepend_choice<T: Copy, E>(
    bit: T,
    (empty, one): (T, T),
    zero: T,
    mut mux: impl FnMut(T, T, T) -> Result<T, E>,
) -> Result<(T, T), E> {
    Ok((mux(bit, zero, empty)?, mux(bit, empty, one)?))
}

/// Update the empty and initial-segment tests for an ordered row of units.
pub fn prepend_unit<T: Copy, E>(
    bit: T,
    (empty, initial): (T, T),
    zero: T,
    mut mux: impl FnMut(T, T, T) -> Result<T, E>,
) -> Result<(T, T), E> {
    Ok((mux(bit, zero, empty)?, mux(bit, initial, empty)?))
}

/// Positive transitive closure. Each pivot reads the previous round only.
/// The caller has checked that the relation is square and charged n³ work.
pub fn paths<T: Copy, E>(
    r: &mut [T],
    n: usize,
    no: T,
    yes: T,
    mut mux: impl FnMut(T, T, T) -> Result<T, E>,
) -> Result<(), E> {
    let mut previous = Vec::with_capacity(n * n);
    for k in (0..n).rev() {
        previous.clear();
        for &edge in r.iter() {
            previous.push(edge);
        }
        for i in 0..n {
            for j in 0..n {
                let p = cell(i, j, n);
                let via = mux(previous[cell(i, k, n)], previous[cell(k, j, n)], no)?;
                r[p] = mux(previous[p], yes, via)?;
            }
        }
    }
    Ok(())
}

/// A direct split is ordered if both children are terminals or test
/// strictly smaller bits. None is a terminal and sorts before every bit.
pub fn ordered_split(bit: usize, low: Option<usize>, high: Option<usize>) -> bool {
    low.max(high) < Some(bit)
}

/// Pick the cheaper reachable branch. Ties go to the false branch.
pub fn choose_high<T: Ord>(low: Option<&T>, high: Option<&T>) -> bool {
    high.is_some_and(|h| low.is_none_or(|l| h < l))
}

/// Minimum source offset making the edge strictly decrease the rank.
/// Caller budgets at most 4,096 relaxations, each increasing the maximum
/// offset by no more than 32 * u32::MAX + 1.
pub fn rank_floor(scale: u64, take: u64, give: u64, target: u64) -> u64 {
    (scale * give + target + 1).saturating_sub(scale * take)
}

/// Positions on the same axis line. The final question slot is part of
/// the suffix. The caller has checked that width * tail fits one batch.
pub fn peers(i: usize, j: usize, width: usize, tail: usize) -> bool {
    i < j && i % tail == j % tail && (i / tail) / width == (j / tail) / width
}

#[cfg(kani)]
mod proofs {
    use super::*;

    #[kani::proof]
    fn projected_parity() {
        let (steps, low, n): (u32, u32, u8) = kani::any();
        let ok = lift_parity(steps, low);
        if steps <= 2 && low < 4 {
            let m = 1u32 << steps;
            assert_eq!(ok, low % m == 3 % m);
            if ok && n % 4 == 3 {
                assert_eq!(u32::from(n) % m, low % m);
            }
        } else {
            assert!(!ok);
        }
    }

    #[kani::proof]
    fn inverse_partition() {
        let (m, s, t): (u8, u8, u8) = kani::any();
        kani::assume((3..=9).contains(&m) && m % 2 == 1 && s < m && t < m);
        let width = inverse_factor(m.into(), s.into()) as u8;
        assert!(width > 0 && width <= m);
        assert_eq!((s * width) % m, 0);
        assert_eq!((s * t) % m, (s * (t % width)) % m);
    }

    #[kani::proof]
    fn history_expansion() {
        let (used, len, count): (usize, usize, usize) = kani::any();
        if fits_history(used, len, count) {
            assert!(len > 0 && count > 0);
            assert!(used < used + len * count && used + len * count <= STATES);
        }
    }

    #[kani::proof]
    fn controlled_variation() {
        let a = usize::from(kani::any::<u8>());
        let b = usize::from(kani::any::<u8>());
        kani::assume(a < BATCH && b < BATCH);
        // Two held axes of sizes two and four flank a four-value sweep.
        let (i, j, k) = (a >> 4, (a >> 2) & 3, a & 3);
        let (x, y, z) = (b >> 4, (b >> 2) & 3, b & 3);
        assert_eq!(peers(a, b, 4, 4), i == x && j < y && k == z);
    }

    #[kani::proof]
    fn least_repair() {
        let scale = u64::from(kani::any::<u8>());
        let take = u64::from(kani::any::<u32>());
        let give = u64::from(kani::any::<u32>());
        let target: u64 = kani::any();
        let delta = 32 * u64::from(u32::MAX) + 1;
        kani::assume(scale > 0 && scale <= 32 && target <= 4095 * delta);
        let source = rank_floor(scale, take, give, target);
        assert!(source <= target + delta);
        assert!(scale * take + source > scale * give + target);
        assert!(source == 0 || scale * take + source - 1 == scale * give + target);
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn canonical_units() {
        let row: [bool; 8] = kani::any();
        let mut state = (true, true);
        for i in (0..8).rev() {
            state = prepend_unit(row[i], state, false, |b, x, y| {
                Ok::<_, ()>(if b { x } else { y })
            })
            .unwrap();
        }
        let count = row.iter().filter(|&&b| b).count();
        assert_eq!(state.0, count == 0);
        assert_eq!(state.1, (0..8).all(|i| row[i] == (i < count)));
    }

    // On three vertices a shortest nonempty walk has at most three edges,
    // including the shortest cycle back to the source.
    #[kani::proof]
    #[kani::unwind(12)]
    fn paths_on_three_vertices() {
        let edges: [bool; 9] = kani::any();
        let mut result = edges;
        paths(&mut result, 3, false, true, |x, y, z| {
            Ok::<_, ()>(if x { y } else { z })
        })
        .unwrap();
        let edge = |i: usize, j: usize| edges[3 * i + j];
        for i in 0..3 {
            for j in 0..3 {
                let mut expected = edge(i, j);
                for k in 0..3 {
                    expected |= edge(i, k) && edge(k, j);
                    for l in 0..3 {
                        expected |= edge(i, k) && edge(k, l) && edge(l, j);
                    }
                }
                assert_eq!(result[3 * i + j], expected);
            }
        }
    }

    #[kani::proof]
    fn direct_split() {
        let (bit, low, high): (usize, Option<usize>, Option<usize>) = kani::any();
        let ordered = ordered_split(bit, low, high);
        let invalid = low.is_some_and(|x| x >= bit) || high.is_some_and(|x| x >= bit);
        assert_eq!(ordered, !invalid);
    }

    #[kani::proof]
    fn choice_suffix() {
        let (bit, count): (bool, u8) = kani::any();
        let state = prepend_choice(bit, (count == 0, count == 1), false, |x, y, z| {
            Ok::<_, ()>(if x { y } else { z })
        })
        .unwrap();
        let total = u16::from(count) + u16::from(bit);
        assert_eq!(state, (total == 0, total == 1));
    }

    #[kani::proof]
    fn membership_slots() {
        let (height, width, i, j, x, y): (u8, u8, u8, u8, u8, u8) = kani::any();
        kani::assume(height <= 128 && width <= 128);
        kani::assume(i < height && x < height && j < width && y < width);
        let pos = |a: u8, b: u8| cell(a.into(), b.into(), width.into());
        assert!(pos(i, j) < usize::from(height) * usize::from(width));
        assert_eq!(pos(i, j) == pos(x, y), i == x && j == y);
    }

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
