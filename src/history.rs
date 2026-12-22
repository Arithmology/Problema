//! Invert finite observations and construct entire families with prescribed
//! endpoints. Only generated propositions and witnesses cross the replay boundary.
use super::*;
use num_bigint::BigUint;

mod completion;
mod window;

struct Design {
    answer: V,
    body: String,
    claims: &'static [&'static str],
}

fn nat(v: &V) -> Result<u64> {
    v.as_u64().context("expected a natural machine integer")
}

fn word(v: &V, collatz: bool) -> Result<Vec<bool>> {
    let s = string(v)?;
    ensure!(
        (1..=limits::STATES).contains(&s.len()),
        "invalid word length"
    );
    let (lo, hi) = if collatz { (b'E', b'O') } else { (b'0', b'1') };
    s.bytes()
        .map(|b| {
            ensure!(b == lo || b == hi, "invalid observation");
            Ok(b == hi)
        })
        .collect()
}

#[derive(Clone, Copy)]
enum Stage {
    Read(bool),
    Affine(u64, u64),
    Tower(u64, u64),
}

// Keep the original route and repetition operators in the formal request.
// Only the untrusted inverse works on the expanded instructions.
fn plan(stages: &V) -> Result<(Vec<Stage>, String)> {
    let mut flat = vec![];
    let mut source = vec![];
    for stage in array(stages)? {
        let (tag, args) = op(stage)?;
        let mut count = 1;
        let (block, expr) = match (tag, args) {
            ("repeat", [n, p]) => {
                count = usize::try_from(nat(n)?)?;
                let (nested, program) = plan(p)?;
                (nested, format!("repeatPlan ({program}) {count}"))
            }
            ("tower", [m, q]) => {
                let (m, q) = (nat(m)?, nat(q)?);
                ensure!(q % 2 == 1, "tower increment must be odd");
                (
                    vec![Stage::Tower(m, q)],
                    format!("[.lift (.tower {m} {q})]"),
                )
            }
            ("affine", [a, b]) => {
                let (a, b) = (nat(a)?, nat(b)?);
                ensure!(a % 2 == 1, "affine multiplier must be odd");
                (
                    vec![Stage::Affine(a, b)],
                    format!("[.lift (.scale {a} {b})]"),
                )
            }
            ("bits" | "collatz", [s]) => {
                let route = tag == "collatz";
                let bits = word(s, route)?;
                let mut block = vec![];
                for &bit in &bits {
                    block.push(Stage::Read(bit));
                    if route && bit {
                        block.push(Stage::Affine(3, 2));
                    }
                }
                let expr = if route {
                    format!("route {bits:?}")
                } else {
                    format!(
                        "[{}]",
                        bits.iter()
                            .map(|b| format!(".read {b}"))
                            .collect::<Vec<_>>()
                            .join(",")
                    )
                };
                (block, expr)
            }
            _ => bail!("invalid history stage"),
        };
        ensure!(
            limits::fits_history(flat.len(), block.len(), count),
            "invalid or oversized history"
        );
        for _ in 0..count {
            flat.extend_from_slice(&block);
        }
        source.push(expr);
    }
    ensure!(!flat.is_empty(), "empty history");
    Ok((flat, source.join(" ++ ")))
}

// Recover a single bit at a time. At bit i the second tower factor is
// 9^(q*2^i) modulo 8*2^width. Never materialize the tower or its orbit.
fn inverse(stages: &[Stage]) -> (BigUint, u64) {
    let mut x = BigUint::zero();
    let mut width = 0;
    for &stage in stages.iter().rev() {
        match stage {
            Stage::Read(bit) => {
                x <<= 1;
                x += u32::from(bit);
                width += 1;
            }
            Stage::Affine(a, b) => {
                let mut value = BigUint::from(b);
                let mut y = BigUint::zero();
                for i in 0..width {
                    if value.bit(i) != x.bit(i) {
                        y.set_bit(i, true);
                        value += BigUint::from(a) << i;
                    }
                }
                x = y;
            }
            Stage::Tower(m, q) => {
                let modulus = BigUint::from(8u32) << width;
                let nine = BigUint::from(9u32);
                let mut value = nine.modpow(&m.into(), &modulus);
                let mut step = nine.modpow(&q.into(), &modulus);
                let mut y = BigUint::zero();
                for i in 0..width {
                    if value.bit(i + 3) != x.bit(i) {
                        y.set_bit(i, true);
                        value = value * &step % &modulus;
                    }
                    step = &step * &step % &modulus;
                }
                x = y;
            }
        }
    }
    (x, width)
}

fn design(input: &V) -> Result<Design> {
    external(input)?;
    ensure!(
        input.to_string().len() <= limits::BYTES,
        "oversized request"
    );
    if has(input, "window") {
        return window::generate(input);
    }
    if !has(input, "stages") {
        return completion::generate(input);
    }
    fields(input, &["stages"])?;
    let (flat, program) = plan(&input["stages"])?;
    let (a, d) = inverse(&flat);
    ensure!(d > 0, "at least one observation required");
    let m = BigUint::one() << d;
    let body = format!(
        r#"open History
def program : Plan := {program}
def intended := History.reference program
def question := History.compiled {a} {m}
def answer (x : Nat) := x%{m}={a}
theorem input : valid program ∧ check program {a} ∧ {m}=2^width program ∧
    {a}<{m} ∧ width program={d} := by decide +kernel
theorem released : Released intended question question.problem answer :=
  History.release input.1 input.2.1 input.2.2.1 input.2.2.2.1
theorem faithful : Faithful intended question question.problem := released.fidelity
theorem coherent : question.problem.coherent := released.coherence
theorem correct : question.problem.valid answer := released.validity
theorem support : Coverage intended.feasible (some {a}) := History.support input.1 input.2.1
theorem continuation (x r : Nat) :
    (accept program x ∧ output program {a}%2^r=output program x%2^r) ↔
      {a}%2^(width program+r)=x%2^(width program+r) :=
  History.inverse input.1 _ _ _ ((check_iff input.1 _).mp input.2.1)
theorem repetitions (n : Nat) :
    ∃ b < 2^({d}*n), ∀ x, accept (repeatPlan program n) x ↔ x%2^({d}*n)=b := by
  simpa only [input.2.2.2.2] using History.unbounded input.1 n"#
    );
    Ok(Design {
        answer: j!({"observations":d,"residue":a.to_string(),"period":m.to_string()}),
        body,
        claims: &["input", "continuation", "repetitions"],
    })
}

/// Release a checked history, or reconstruct and check a supplied report.
pub fn certify(input: &V, expected: Option<&V>, emit: Option<&Path>) -> Result<V> {
    let d = design(input)?;
    let source = format!(
        "{}namespace Designed\nset_option maxRecDepth 8192\nset_option exponentiation.threshold 32768\n{}\nend Designed\n",
        replay::HEADER,
        d.body
    );
    let targets = d
        .claims
        .iter()
        .copied()
        .chain(["released", "faithful", "coherent", "correct", "support"])
        .map(|s| format!("Designed.{s}"))
        .collect::<Vec<_>>();
    replay::report(input, expected, emit, d.answer, &source, &targets)
}

#[cfg(test)]
mod tests;
