//! Matched designs. The family compiler supplies the two facets of each
//! problem. Their relationship is a separate, independently replayed question.
use super::*;

mod fork;
mod grid;

struct Design {
    answer: V,
    source: String,
    targets: Vec<String>,
}

impl Design {
    fn finish(mut self, body: &str, names: &[&str]) -> Self {
        self.source += &format!("namespace Matched\n{body}\nend Matched\n");
        self.targets
            .extend(names.iter().map(|n| format!("Matched.{n}")));
        self
    }
}

fn design(input: &V) -> Result<Design> {
    external(input)?;
    ensure!(input.to_string().len() <= limits::BYTES, "oversized design");
    if has(input, "family") {
        grid::generate(input)
    } else {
        fork::generate(input)
    }
}

/// Generate or replay a design. The original request is always required.
/// No user-supplied source code or proof names enter the checker.
pub fn certify(input: &V, expected: Option<&V>, emit: Option<&Path>) -> Result<V> {
    let d = design(input)?;
    replay::report(input, expected, emit, d.answer, &d.source, &d.targets)
}

#[cfg(test)]
mod tests;
