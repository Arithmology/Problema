//! Guarded positive Horn rules. The candidate solver iterates the immediate
//! consequence operator on bit sets. Lean constructs a chronological proof.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from the distinct defined results of the inductive rules. Atoms start at zero. Each rule gives its conclusion, required premises and an optional guard. Guards and positive predicates require a defined positive value. Members form the least set closed under the rules. Project reads their labels. Invariant tests inclusion of all members, closed tests closure and fixed tests equality with the immediate consequences. Proof requires justified steps in order including the goal. Tests give 1 if true and 0 otherwise.";
pub(crate) const OPERATORS: &[&str] = &[
    "induction",
    "rules",
    "rule",
    "premises",
    "members",
    "size",
    "project",
    "derivable",
    "invariant",
    "closed",
    "fixed",
    "proof",
    "steps",
    "atoms",
    "positive",
];

pub(crate) fn system(e: &V) -> Result<(usize, &[V], &[V])> {
    let ("induction", [s, qs @ ..]) = op(e)? else {
        bail!("expected an inductive system")
    };
    let ("rules", [n, rs @ ..]) = op(s)? else {
        bail!("expected an atom count and rules")
    };
    let n = n
        .as_u64()
        .filter(|&n| n <= 64)
        .context("expected 0 to 64 atoms")?;
    ensure!(
        rs.len() <= 64 && qs.len() <= 16,
        "at most 64 rules and 16 queries"
    );
    Ok((n as usize, rs, qs))
}

fn atom(v: &V, n: usize) -> Result<usize> {
    let i = v.as_u64().context("expected a fixed atom index")?;
    ensure!(i < n as u64, "atom outside the system");
    Ok(i as usize)
}

fn indices(v: &V, tag: &str, n: usize) -> Result<Vec<usize>> {
    let (name, xs) = op(v)?;
    ensure!(name == tag && xs.len() <= 64, "expected up to 64 {tag}");
    collect(xs.iter().map(|x| atom(x, n)))
}

fn column(v: &V, n: usize) -> Result<&[V]> {
    let ("values", xs) = op(v)? else {
        bail!("expected values")
    };
    ensure!(xs.len() == n, "expected one value per atom");
    Ok(xs)
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let (n, rs, qs) = system(e)?;
    let mut nodes = 0;
    let mut weight = rs.len();
    let mut rules = vec![];
    for r in rs {
        let ("rule", [x, body, guard @ ..]) = op(r)? else {
            bail!("expected conclusion, premises and optional guard")
        };
        let x = atom(x, n)?;
        let ids = indices(body, "premises", n)?;
        weight += ids.len();
        let enabled = match guard {
            [] => "true".into(),
            [g] => format!(
                "(Induction.positive {}.eval)",
                fractions::term(g, 1, &mut nodes)?
            ),
            _ => bail!("expected at most one rule guard"),
        };
        rules.push(format!("⟨{x}, {ids:?}, {enabled}⟩"));
    }
    weight += nodes;
    let mut terms = |v| -> Result<String> {
        let vs = collect(
            column(v, n)?
                .iter()
                .map(|x| fractions::term(x, 1, &mut nodes)),
        )?;
        Ok(format!("([{}].map Fraction.Term.eval)", vs.join(", ")))
    };
    let mut queries = vec![];
    let mut outputs = 0;
    // At most n rounds to saturate. Also account for tests that rescan
    // rules per atom or step, and for list membership within each scan.
    let mut scans = n;
    let mut width = n.max(1);
    for q in qs {
        outputs += 1;
        queries.push(match op(q)? {
            ("members", []) => {
                outputs += n.saturating_sub(1);
                ".members".into()
            }
            ("size", []) => ".size".into(),
            ("project", [v]) => {
                outputs += n.saturating_sub(1);
                format!("(.project {})", terms(v)?)
            }
            ("derivable", [x]) => format!("(.derivable {})", atom(x, n)?),
            (tag @ ("closed" | "fixed" | "invariant"), [p]) => {
                scans += if tag == "fixed" { n } else { 1 };
                let predicate = match op(p)? {
                    ("atoms", _) => {
                        let ids = indices(p, "atoms", n)?;
                        width = width.max(ids.len());
                        format!("(Induction.atoms {ids:?})")
                    }
                    ("positive", [v]) => format!("(Induction.predicate {})", terms(v)?),
                    _ => bail!("expected an atom set or positive predicate"),
                };
                format!("(.{tag} {predicate})")
            }
            ("proof", [x, steps]) => {
                let ids = indices(steps, "steps", n)?;
                scans += ids.len();
                width = width.max(ids.len());
                format!("(.proof {} {ids:?})", atom(x, n)?)
            }
            _ => bail!("invalid induction query"),
        });
    }
    ensure!(
        outputs <= 128 && weight <= 384 && weight * scans * width <= 524_288,
        "induction computation too large"
    );
    Ok(format!(
        "(Induction.solve {n} [{}] [{}])",
        rules.join(", "),
        queries.join(", ")
    ))
}

// Re-read the displayed clauses, predicates and certificates directly.
pub(crate) fn reading(e: &V) -> Result<String> {
    let (n, rs, qs) = system(e)?;
    let mut clauses = vec![];
    for r in rs {
        let (x, body, active) = match op(r)? {
            ("rule", [x, b]) => (x, b, "true".into()),
            ("rule", [x, b, g]) => (
                x,
                b,
                format!("({}.any fun y => decide (0 < y))", reference::fraction(g)?),
            ),
            _ => bail!("invalid inductive rule"),
        };
        clauses.push(format!(
            "(Induction.Rule.mk {} {:?} {active})",
            atom(x, n)?,
            indices(body, "premises", n)?
        ));
    }
    let predicate = |p| -> Result<String> {
        Ok(match op(p)? {
            ("atoms", _) => format!("(fun i => List.contains {:?} i)", indices(p, "atoms", n)?),
            ("positive", [v]) => {
                column(v, n)?;
                let xs = reference::column(v, "values")?;
                format!(
                    "(fun i => (({xs} : List (Option Rat))[i.val]?.join).any fun y => decide (0 < y))"
                )
            }
            _ => bail!("invalid predicate"),
        })
    };
    let mut out = vec![];
    for q in qs {
        out.push(match op(q)? {
            ("members", []) => ".members".into(),
            ("size", []) => ".size".into(),
            ("project", [v]) => {
                column(v, n)?;
                format!("(.project {})", reference::column(v, "values")?)
            }
            ("derivable", [x]) => format!("(.derivable {})", atom(x, n)?),
            ("invariant", [p]) => format!("(.invariant {})", predicate(p)?),
            ("closed", [p]) => format!("(.closed {})", predicate(p)?),
            ("fixed", [p]) => format!("(.fixed {})", predicate(p)?),
            ("proof", [x, s]) => format!("(.proof {} {:?})", atom(x, n)?, indices(s, "steps", n)?),
            _ => bail!("invalid induction question"),
        });
    }
    Ok(format!(
        "(Induction.reading {n} [{}] [{}])",
        clauses.join(", "),
        out.join(", ")
    ))
}

fn positive(v: &V) -> Result<bool> {
    Ok(fractions::eval(v)?.is_some_and(|x| x.0.is_positive()))
}

fn mask(xs: Vec<usize>) -> u64 {
    xs.into_iter().fold(0, |s, i| s | (1 << i))
}

fn predicate(p: &V, n: usize) -> Result<u64> {
    match op(p)? {
        ("atoms", _) => Ok(mask(indices(p, "atoms", n)?)),
        ("positive", [v]) => {
            let mut s = 0;
            for (i, x) in column(v, n)?.iter().enumerate() {
                if positive(x)? {
                    s |= 1 << i;
                }
            }
            Ok(s)
        }
        _ => bail!("invalid induction predicate"),
    }
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let (n, rs, qs) = system(e)?;
    let mut clauses = vec![];
    for r in rs {
        let ("rule", [x, b, guard @ ..]) = op(r)? else {
            bail!("invalid rule")
        };
        ensure!(guard.len() <= 1, "too many guards");
        let head = 1u64 << atom(x, n)?;
        let premises = mask(indices(b, "premises", n)?);
        if guard.is_empty() || positive(&guard[0])? {
            clauses.push((head, premises));
        }
    }
    let consequence = |s: u64| {
        clauses
            .iter()
            .filter(|(_, body)| *body & !s == 0)
            .fold(0u64, |acc, (head, _)| acc | head)
    };
    let mut least = 0;
    loop {
        let next = consequence(least);
        if next == least {
            break;
        }
        least = next;
    }
    let scalar = |i: usize| Some(Fraction(Z::from(i), Z::one()));
    let has = |i: usize| least & (1 << i) != 0;
    let mut out = vec![];
    for q in qs {
        let test = match op(q)? {
            ("members", []) => {
                out.extend((0..n).filter(|&i| has(i)).map(scalar));
                continue;
            }
            ("size", []) => {
                out.push(scalar(least.count_ones() as usize));
                continue;
            }
            ("project", [v]) => {
                for (i, x) in column(v, n)?.iter().enumerate() {
                    if has(i) {
                        out.push(fractions::eval(x)?);
                    }
                }
                continue;
            }
            ("derivable", [x]) => has(atom(x, n)?),
            ("invariant", [p]) => least & !predicate(p, n)? == 0,
            ("closed", [p]) => {
                let s = predicate(p, n)?;
                consequence(s) & !s == 0
            }
            ("fixed", [p]) => {
                let s = predicate(p, n)?;
                consequence(s) == s
            }
            ("proof", [x, s]) => {
                let mut known = 0;
                let valid = indices(s, "steps", n)?.into_iter().all(|i| {
                    let bit = 1 << i;
                    let supported = consequence(known) & bit != 0;
                    known |= bit;
                    supported
                });
                valid && known & (1 << atom(x, n)?) != 0
            }
            _ => bail!("invalid induction query"),
        };
        out.push(scalar(usize::from(test)));
    }
    Ok(out)
}

#[cfg(test)]
mod tests;
