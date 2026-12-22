//! Discovery is untrusted. Only the original input and freshly synthesized
//! proof obligations reach the two checkers.
use super::*;
use num_bigint::BigUint;

mod blocks;
pub(crate) mod delayed;
mod ranking;

struct Proof {
    answer: V,
    lean: String,
    targets: Vec<String>,
}

impl Proof {
    fn new(answer: V, source: String, names: &[&str]) -> Self {
        Self {
            answer,
            lean: format!(
                "{}namespace Synthesized\n{source}\nend Synthesized\n",
                replay::HEADER
            ),
            targets: names
                .iter()
                .copied()
                .chain(["faithful", "coherent", "correct", "released"])
                .map(|n| format!("Synthesized.{n}"))
                .collect(),
        }
    }
}

fn nat(x: &V) -> Result<u64> {
    x.as_u64().context("expected a natural machine integer")
}

fn propose(input: &V) -> Result<Proof> {
    if has(input, "edges") {
        ranking::discover(input)
    } else if has(input, "mul") {
        blocks::discover(input)
    } else {
        delayed::discover(input)
    }
}

/// Generate or replay a certificate. A rejected search, timeout or mismatch
/// releases neither a theorem nor a report.
pub fn certify(input: &V, expected: Option<&V>, emit: Option<&Path>) -> Result<V> {
    external(input)?;
    ensure!(
        input.to_string().len() <= limits::BYTES,
        "oversized request"
    );
    let result = propose(input)?;
    replay::report(
        input,
        expected,
        emit,
        result.answer,
        &result.lean,
        &result.targets,
    )
}

#[cfg(test)]
mod tests;
