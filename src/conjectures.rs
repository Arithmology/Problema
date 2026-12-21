//! Finite definite Horn theories. Rust uses a queue of fresh conclusions and
//! prunes supersets of successful hypotheses. Lean checks synchronous proofs.
use super::*;
use fractions::Fraction;
use std::collections::VecDeque;

pub(crate) const WORDING: &str = "Choose $x from the distinct defined results in a definite Horn theory. Atoms start at zero. Each horn clause lists a guard, a head and all required premises. Only defined positive guards enable clauses. Use theorems to list all atoms implied by the given assumptions. Follows returns 1 for entailment and 0 otherwise. Height gives the shortest proof height, with assumptions at zero and facts at one. Refute gives the least countermodel. Explain generates all inclusion-minimal subsets of the given pool that imply the goal. Sets use bit i for atom i.";
pub(crate) const OPERATORS: &[&str] = &[
    "conjectures",
    "theory",
    "horn",
    "given",
    "explain",
    "theorems",
    "follows",
    "height",
    "refute",
];

fn fixed(v: &V) -> Result<usize> {
    v.as_u64()
        .and_then(|i| usize::try_from(i).ok())
        .context("expected a fixed natural number")
}

// Validate structural parameters and bound the whole search before expanding
// any hypothesis pool. The estimate counts all single-deletion checks.
fn problem(e: &V) -> Result<(usize, &[V], &[V])> {
    let ("conjectures", [size, t, qs @ ..]) = op(e)? else {
        bail!("expected an alphabet size and a theory")
    };
    let n = fixed(size)?;
    let ("theory", rs) = op(t)? else {
        bail!("expected a Horn theory")
    };
    ensure!(
        n <= 64 && rs.len() <= 64 && qs.len() <= 16,
        "at most 64 atoms, 64 clauses and 16 queries"
    );
    let atom = |v: &V| -> Result<()> {
        ensure!(fixed(v)? < n, "atom outside the alphabet");
        Ok(())
    };
    let mut nodes = 0;
    let mut entries = 0;
    for r in rs {
        let ("horn", [guard, head, body @ ..]) = op(r)? else {
            bail!("expected a guard, head and premises")
        };
        fractions::term(guard, 1, &mut nodes)?;
        atom(head)?;
        body.iter().try_for_each(atom)?;
        entries += body.len();
    }
    let step = 1 + rs.len() + entries;
    let mut slots = 0;
    let mut searches = 0;
    for q in qs {
        let (tag, [given, rest @ ..]) = op(q)? else {
            bail!("missing assumptions")
        };
        let ("given", xs) = op(given)? else {
            bail!("expected given atoms")
        };
        xs.iter().try_for_each(atom)?;
        entries += xs.len();
        let (calls, results) = match (tag, rest) {
            ("theorems", []) => (1, n),
            ("explain", [g]) => {
                atom(g)?;
                ensure!(xs.len() <= 7, "at most seven candidate hypotheses");
                let count = 1 << xs.len();
                (count * (1 + xs.len()), count)
            }
            ("height" | "follows" | "refute", [g]) => {
                atom(g)?;
                (if tag == "height" { n + 1 } else { 1 }, 1)
            }
            _ => bail!("invalid conjecture query"),
        };
        slots += results;
        searches += calls;
    }
    ensure!(
        entries <= 256 && slots <= 128 && searches * (n + 1) * step <= 131_072,
        "Horn search too large"
    );
    Ok((n, rs, qs))
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let (n, rs, qs) = problem(e)?;
    let atom = |v: &V| Ok(format!("⟨{},of_decide_eq_true rfl⟩", fixed(v)?));
    let context = |xs: &[V]| -> Result<String> {
        Ok(format!("[{}]", collect(xs.iter().map(atom))?.join(", ")))
    };
    let mut nodes = 0;
    let rules = collect(rs.iter().map(|r| {
        let [w, a, body @ ..] = op(r)?.1 else {
            bail!("incomplete Horn clause")
        };
        Ok(format!(
            "⟨{}.eval, {}, {}⟩",
            fractions::term(w, 1, &mut nodes)?,
            atom(a)?,
            context(body)?
        ))
    }))?;
    let queries = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            ("theorems", [h]) => format!("(.theorems {})", context(op(h)?.1)?),
            (tag @ ("height" | "explain" | "follows" | "refute"), [h, g]) => {
                format!("(.{tag} {} {})", context(op(h)?.1)?, atom(g)?)
            }
            _ => bail!("invalid conjecture query"),
        })
    }))?;
    Ok(format!(
        "(Conjecture.solve {n} [{}] [{}])",
        rules.join(", "),
        queries.join(", ")
    ))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    let (n, rs, qs) = problem(e)?;
    let label = |v: &V| Ok(format!("(Fin.mk {} (by decide))", fixed(v)?));
    let mut clauses = vec![];
    for r in rs {
        let ("horn", [weight, head, inputs @ ..]) = op(r)? else {
            bail!("expected a Horn clause")
        };
        let premises = collect(inputs.iter().map(label))?;
        clauses.push(format!(
            "(Conjecture.Rule.mk {} {} [{}])",
            reference::fraction(weight)?,
            label(head)?,
            premises.join(", ")
        ));
    }
    let mut queries = vec![];
    for q in qs {
        let ("given", assumptions) = op(&q[1])? else {
            bail!("expected assumptions")
        };
        let args = collect(assumptions.iter().map(label))?.join(", ");
        queries.push(match op(q)? {
            ("theorems", [_]) => format!("(.theorems [{args}])"),
            ("explain", [_, target]) => format!("(.explain [{args}] {})", label(target)?),
            ("follows", [_, target]) => format!("(.follows [{args}] {})", label(target)?),
            ("height", [_, target]) => format!("(.height [{args}] {})", label(target)?),
            ("refute", [_, target]) => format!("(.refute [{args}] {})", label(target)?),
            _ => bail!("invalid conjecture query"),
        });
    }
    Ok(format!(
        "(Conjecture.reading {n} [{}] [{}])",
        clauses.join(", "),
        queries.join(", ")
    ))
}

struct Theory {
    heads: Vec<usize>,
    sizes: Vec<usize>,
    uses: Vec<Vec<usize>>,
}

impl Theory {
    fn new(n: usize, rs: &[V]) -> Result<Self> {
        let mut t = Self {
            heads: vec![],
            sizes: vec![],
            uses: vec![vec![]; n],
        };
        for r in rs {
            let [guard, head, body @ ..] = op(r)?.1 else {
                bail!("incomplete Horn clause")
            };
            if fractions::eval(guard)?.is_some_and(|x| x.0.is_positive()) {
                for a in body {
                    t.uses[fixed(a)?].push(t.heads.len());
                }
                t.heads.push(fixed(head)?);
                t.sizes.push(body.len());
            }
        }
        Ok(t)
    }

    // Process atoms in increasing proof height. The last premise to arrive
    // determines the minimum height of a proof using that rule.
    fn heights(&self, given: &[usize]) -> Vec<Option<usize>> {
        let mut depth = vec![None; self.uses.len()];
        let mut pending = self.sizes.clone();
        let mut queue = VecDeque::new();
        queue.extend(given.iter().map(|&x| (x, 0)));
        for (&head, &size) in self.heads.iter().zip(&pending) {
            if size == 0 {
                queue.push_back((head, 1));
            }
        }
        while let Some((a, d)) = queue.pop_front() {
            if depth[a].is_some() {
                continue;
            }
            depth[a] = Some(d);
            for &r in &self.uses[a] {
                pending[r] -= 1;
                if pending[r] == 0 {
                    queue.push_back((self.heads[r], d + 1));
                }
            }
        }
        depth
    }

    fn explain(&self, pool: &[usize], g: usize) -> Vec<u64> {
        let mut minimal = vec![];
        // Smaller position masks precede all their strict supersets. The
        // first hypothesis carries the highest position bit.
        for code in 0..1usize << pool.len() {
            let h = pool
                .iter()
                .rev()
                .enumerate()
                .filter_map(|(i, &x)| (code >> i & 1 == 1).then_some(x))
                .collect::<Vec<_>>();
            let mask = h.iter().fold(0u64, |m, x| m | 1 << x);
            if minimal.iter().any(|&s| s != mask && s & mask == s) {
                continue;
            }
            if self.heights(&h)[g].is_some() {
                minimal.push(mask);
            }
        }
        minimal
    }
}

fn scalar(x: impl Into<Z>) -> Option<Fraction> {
    Some(Fraction(x.into(), Z::one()))
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let (n, rs, qs) = problem(e)?;
    let t = Theory::new(n, rs)?;
    let mut out = vec![];
    for q in qs {
        let h = collect(op(&q[1])?.1.iter().map(fixed))?;
        if q[0] == "explain" {
            out.extend(t.explain(&h, fixed(&q[2])?).into_iter().map(scalar));
            continue;
        }
        let depths = t.heights(&h);
        let true_atoms = depths.iter().enumerate().filter_map(|(a, d)| d.map(|_| a));
        match op(q)? {
            ("theorems", [_]) => out.extend(true_atoms.map(scalar)),
            ("height", [_, g]) => out.push(depths[fixed(g)?].and_then(scalar)),
            ("follows", [_, g]) => out.push(scalar(usize::from(depths[fixed(g)?].is_some()))),
            ("refute", [_, g]) => out.push(if depths[fixed(g)?].is_some() {
                None
            } else {
                scalar(true_atoms.fold(0u64, |m, a| m | 1 << a))
            }),
            _ => bail!("invalid conjecture query"),
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests;
