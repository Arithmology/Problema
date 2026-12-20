//! Orbits of colorings. Rust follows the cycles of each permutation.
//! Lean proves closed formulas for the numbers of free positions.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined counts of ring colorings and their sums and products. Necklaces identify rotations. Bracelets also identify reflections. Each ring gives its length and a nonnegative integer number of colors. The empty ring has one coloring. Each count requires all its inputs to be defined.";
pub(crate) const OPERATORS: &[&str] = &["symmetry", "necklaces", "bracelets"];

fn length(v: &V) -> Result<usize> {
    let n = v
        .as_u64()
        .filter(|n| *n <= 128)
        .context("expected a fixed ring length from 0 to 128")?;
    Ok(n as usize)
}

fn compile(q: &V, depth: usize, nodes: &mut usize, work: &mut usize) -> Result<String> {
    *nodes += 1;
    ensure!(depth <= 8 && *nodes <= 127, "symmetry expression too large");
    Ok(match op(q)? {
        (mode @ ("necklaces" | "bracelets"), [n, k]) => {
            let n = length(n)?;
            let before = *nodes;
            let colors = fractions::term(k, 1, nodes)?;
            *work += n * (*nodes - before);
            ensure!(*work <= 256, "symmetry powers too large");
            format!("(Symmetry.Query.ring .{mode} {n} {colors}.eval)")
        }
        (op @ ("add" | "mul"), [x, y]) => format!(
            "(Symmetry.Query.{op} {} {})",
            compile(x, depth + 1, nodes, work)?,
            compile(y, depth + 1, nodes, work)?
        ),
        _ => bail!("invalid symmetry query"),
    })
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("symmetry", qs) = op(e)? else {
        bail!("expected symmetry")
    };
    ensure!(qs.len() <= 32, "at most 32 symmetry queries");
    let (mut nodes, mut work) = (0, 0);
    let rows = collect(qs.iter().map(|q| compile(q, 1, &mut nodes, &mut work)))?;
    Ok(format!("(Symmetry.solve [{}])", rows.join(", ")))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    fn read(q: &V) -> Result<String> {
        Ok(match op(q)? {
            ("necklaces", [n, k]) => format!(
                "(Symmetry.Query.ring Symmetry.Mode.necklaces {} {})",
                length(n)?,
                reference::fraction(k)?
            ),
            ("bracelets", [n, k]) => format!(
                "(Symmetry.Query.ring Symmetry.Mode.bracelets {} {})",
                length(n)?,
                reference::fraction(k)?
            ),
            ("add", [x, y]) => format!("(Symmetry.Query.add {} {})", read(x)?, read(y)?),
            ("mul", [x, y]) => format!("(Symmetry.Query.mul {} {})", read(x)?, read(y)?),
            _ => bail!("invalid orbit count"),
        })
    }
    let ("symmetry", qs) = op(e)? else {
        bail!("expected orbit counts")
    };
    let rows = collect(qs.iter().map(read))?;
    Ok(format!("(Symmetry.reading [{}])", rows.join(", ")))
}

// Each cycle must be monochromatic. Accumulate transformations with
// equal cycle counts before raising the palette size to their powers.
fn orbits(n: usize, colors: &Z, mirrors: bool) -> Z {
    if n == 0 {
        return Z::one();
    }
    let mut frequency = vec![0usize; n + 1];
    let mut seen = vec![false; n];
    for flip in 0..=usize::from(mirrors) {
        for a in 0..n {
            seen.fill(false);
            let mut cycles = 0;
            for i in 0..n {
                if seen[i] {
                    continue;
                }
                cycles += 1;
                let mut j = i;
                while !seen[j] {
                    seen[j] = true;
                    j = if flip == 1 {
                        (a + n - j) % n
                    } else {
                        (a + j) % n
                    };
                }
            }
            frequency[cycles] += 1;
        }
    }
    let total: Z = frequency
        .iter()
        .enumerate()
        .filter(|(_, f)| **f != 0)
        .map(|(i, f)| colors.pow(i as u32) * *f)
        .sum();
    total / frequency.iter().sum::<usize>()
}

fn evaluate(q: &V) -> Result<Option<Z>> {
    let count = match op(q)? {
        (mode @ ("necklaces" | "bracelets"), [size, palette]) => {
            let n = length(size)?;
            let Some(Fraction(k, d)) = fractions::eval(palette)? else {
                return Ok(None);
            };
            if !d.is_one() || k.is_negative() {
                return Ok(None);
            }
            orbits(n, &k, mode == "bracelets")
        }
        (op @ ("add" | "mul"), [x, y]) => {
            let (Some(a), Some(b)) = (evaluate(x)?, evaluate(y)?) else {
                return Ok(None);
            };
            if op == "add" { a + b } else { a * b }
        }
        _ => bail!("invalid symmetry query"),
    };
    ensure!(count.bits() <= 8192, "orbit count too large");
    Ok(Some(count))
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("symmetry", qs) = op(e)? else {
        bail!("expected symmetry")
    };
    collect(
        qs.iter()
            .map(|q| Ok(evaluate(q)?.map(|x| Fraction(x, Z::one())))),
    )
}

pub(crate) fn check_size(e: &V) -> Result<()> {
    values(e).map(|_| ())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        generate::propose,
        tests::{certify, example, reject_lean},
    };

    #[test]
    fn direct_enumeration() {
        // Keep only lexicographically minimal rotations, optionally
        // comparing with rotations of the reversed word as well.
        for n in 0..=8 {
            for k in 0usize..=3 {
                for mirrors in [false, true] {
                    let mut count = 0;
                    for mut code in 0..k.pow(n as u32) {
                        let word: Vec<_> = (0..n)
                            .map(|_| {
                                let x = code % k;
                                code /= k;
                                x
                            })
                            .collect();
                        let mut test = word.clone();
                        let mut minimum = true;
                        for _ in 0..=usize::from(mirrors) {
                            for _ in 0..n {
                                test.rotate_left(1);
                                minimum &= word <= test;
                            }
                            test.reverse();
                        }
                        count += usize::from(minimum);
                    }
                    assert_eq!(
                        orbits(n, &k.into(), mirrors),
                        Z::from(count),
                        "{n} {k} {mirrors}"
                    );
                }
            }
        }
    }

    #[test]
    fn symmetry_certificates() -> Result<()> {
        let grid = family::expand(&example("symmetry"))?;
        let problems = vec![
            grid[0].clone(),
            grid[9].clone(),
            grid[18].clone(),
            j!({"where":["symmetry",["bracelets",0,0],["necklaces",0,2],["bracelets",3,0]],"ask":"all"}),
            j!({"where":["symmetry",["necklaces",0,["div",1,2]],["bracelets",0,["div",1,0]]],"ask":"count"}),
            j!({"where":["symmetry",["mul",["necklaces",3,["div",6,2]],["bracelets",3,3]],["add",["necklaces",3,3],["bracelets",3,3]]],"ask":"all"}),
            j!({"where":["symmetry",["add",["necklaces",1,3],["bracelets",1,["when",["lt",1,0],0]]],["bracelets",2,3]],"ask":"unique"}),
        ];
        let bs = certify(problems.clone())?;
        assert_eq!(bs[0]["refutation"], j!(["empty"]));
        assert_eq!(bs[1]["answer"], j!([1, 1]));
        assert_eq!(bs[2]["answer"], j!([[14, 1], [13, 1]]));
        assert_eq!(bs[3]["answer"], j!([[1, 1], [0, 1]]));
        assert_eq!(bs[4]["answer"], 0);
        assert_eq!(bs[5]["answer"], j!([[110, 1], [21, 1]]));
        assert_eq!(bs[6]["answer"], j!([6, 1]));
        let case = verify::prepare(&problems[2], bs[2].clone(), Judgment::Fidelity, 0)?;
        let altered = case
            .code
            .replacen("Symmetry.Mode.necklaces", "Symmetry.Mode.bracelets", 1);
        assert_ne!(altered, case.code);
        reject_lean(&altered, &case.targets);
        Ok(())
    }

    #[test]
    fn syntax_and_limits() -> Result<()> {
        let ring = j!(["bracelets", 1, 2]);
        let mut deep = ring.clone();
        for _ in 0..8 {
            deep = j!(["mul", ring, deep]);
        }
        let mut many = vec![j!("symmetry")];
        many.extend(vec![ring.clone(); 33]);
        for q in [
            deep,
            j!(["necklaces", -1, 3]),
            j!(["bracelets", 129, 3]),
            j!(["bracelets", param(0), 3]),
            j!(["necklaces", ["add", 1, 1], 3]),
            j!(["bracelets", 1, "injected"]),
            j!(["bracelets", 1]),
            j!(["necklaces", 1, 2, 3]),
            j!(["rings", 2, 3]),
            j!(["add", ring]),
            j!(["sub", ring, ring]),
            j!(["mul", ring, 1]),
            j!(["bracelets", 128, ["add", 1, 2]]),
        ] {
            assert!(raw(&j!(["symmetry", q])).is_err(), "{q}");
        }
        assert!(raw(&j!(many)).is_err());
        let huge = j!({"where":["symmetry",["necklaces",128,10i128.pow(30)]],"ask":"unique"});
        assert!(propose(&huge).is_err());
        let edge = j!(["symmetry", ["bracelets", 128, 2], ["necklaces", 128, 2]]);
        raw(&edge)?;
        let values = values(&edge)?;
        assert!(values[0] < values[1]);
        assert!(values[0].as_ref().unwrap().0 > Z::one() << 120);
        Ok(())
    }
}
