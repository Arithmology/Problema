//! Connected components of finite subspaces. Lean checks walk closure
//! against separation by clopens. Rust merges comparable point classes.
use super::*;
use fractions::Fraction;
use topology::{indices, point, space};

pub(crate) const WORDING: &str = "Choose $x from the distinct defined results for connected components of a finite subspace. Points start at zero. The space lists its size and subbasic opens. Sublevels include equality and require defined thresholds and heights. Representatives are least indices. Tests give 1 for true and 0 for false. The empty space is connected.";
pub(crate) const OPERATORS: &[&str] = &[
    "components",
    "whole",
    "component",
    "same",
    "representatives",
    "sizes",
    "componentcount",
    "clopen",
    "clopencount",
];

fn heights(v: &V, n: usize) -> Result<&[V]> {
    let ("values", xs) = op(v)? else {
        bail!("expected heights")
    };
    ensure!(xs.len() == n, "one height required per point");
    Ok(xs)
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("components", [s, a, qs @ ..]) = op(e)? else {
        bail!("expected a finite space and a subspace")
    };
    let (n, gs) = space(s)?;
    ensure!(qs.len() <= 16, "at most 16 component queries");
    // Charge for all pivots, subbasis and subspace checks, and query
    // tests before constructing either concrete or symbolic certificates.
    let mut work = n + qs.len();
    let generators = collect(gs.iter().map(|g| {
        let ids = indices(g, n)?;
        work += ids.len() + 1;
        Ok(format!("(Topology.points {ids:?})"))
    }))?;
    let selected = match op(a)? {
        ("whole", []) => "(some (fun _ => true))".into(),
        ("points", _) => {
            let ids = indices(a, n)?;
            work += ids.len();
            format!("(some (Topology.points {ids:?}))")
        }
        ("sublevel", [t, v]) => {
            let mut nodes = 0;
            let c = fractions::term(t, 1, &mut nodes)?;
            let xs = collect(
                heights(v, n)?
                    .iter()
                    .map(|x| fractions::term(x, 1, &mut nodes)),
            )?;
            work += nodes;
            format!(
                "(Topology.below {c}.eval ([{}].map Fraction.Term.eval))",
                xs.join(", ")
            )
        }
        _ => bail!("invalid subspace"),
    };
    let mut results = 0;
    let mut queries = vec![];
    for q in qs {
        let (term, outputs) = match op(q)? {
            ("connected", []) => (".connected".into(), 1),
            ("clopen", [u]) => {
                let ids = indices(u, n)?;
                work += ids.len();
                (format!("(.clopen (Topology.points {ids:?}))"), 1)
            }
            ("same", [x, y]) => (format!("(.same {} {})", point(x, n)?, point(y, n)?), 1),
            ("component", [x]) => (format!("(.component {})", point(x, n)?), n),
            ("representatives", []) => (".representatives".into(), n),
            ("sizes", []) => (".sizes".into(), n),
            ("componentcount", []) => (".count".into(), 1),
            ("clopencount", []) => (".clopencount".into(), 1),
            _ => bail!("invalid component query"),
        };
        results += outputs;
        queries.push(term);
    }
    ensure!(
        n * n * work <= 131_072 && results <= 128,
        "component computation too large"
    );
    Ok(format!(
        "(Connected.solve {n} [{}] {selected} [{}])",
        generators.join(", "),
        queries.join(", ")
    ))
}

// Independently translate membership, scalar expressions and query order.
pub(crate) fn reading(e: &V) -> Result<String> {
    fn region(v: &V, n: usize) -> Result<String> {
        let ids = indices(v, n)?;
        Ok(format!("(fun i => decide (i.val ∈ ({ids:?} : List Nat)))"))
    }
    let ("components", [source, subset, qs @ ..]) = op(e)? else {
        bail!("missing space or subset")
    };
    let (n, sets) = space(source)?;
    let gs = collect(sets.iter().map(|v| region(v, n)))?;
    let a = match op(subset)? {
        ("points", _) => format!("(some {})", region(subset, n)?),
        ("whole", []) => "(some (fun _ => true))".into(),
        ("sublevel", [t, v]) => {
            heights(v, n)?;
            format!(
                "(Topology.below {} {})",
                reference::fraction(t)?,
                reference::column(v, "values")?
            )
        }
        _ => bail!("invalid subspace"),
    };
    let mut queries = vec![];
    for q in qs {
        queries.push(match op(q)? {
            ("component", [x]) => format!("(.component {})", point(x, n)?),
            ("same", [x, y]) => format!("(.same {} {})", point(x, n)?, point(y, n)?),
            ("clopen", [u]) => format!("(.clopen {})", region(u, n)?),
            ("connected", []) => ".connected".into(),
            ("componentcount", []) => ".count".into(),
            ("sizes", []) => ".sizes".into(),
            ("representatives", []) => ".representatives".into(),
            ("clopencount", []) => ".clopencount".into(),
            _ => bail!("invalid query"),
        });
    }
    Ok(format!(
        "(Connected.reading {n} [{}] {a} [{}])",
        gs.join(", "),
        queries.join(", ")
    ))
}

pub(crate) fn mask(v: &V, n: usize) -> Result<u32> {
    Ok(indices(v, n)?
        .into_iter()
        .fold(0, |bits, i| bits | (1 << i)))
}

pub(crate) fn selected(v: &V, n: usize) -> Result<Option<u32>> {
    Ok(Some(match op(v)? {
        ("points", _) => mask(v, n)?,
        ("whole", []) => (0..n).fold(0, |bits, i| bits | (1 << i)),
        ("sublevel", [t, vals]) => {
            let Some(c) = fractions::eval(t)? else {
                return Ok(None);
            };
            let mut bits = 0;
            for (i, x) in heights(vals, n)?.iter().enumerate() {
                let Some(h) = fractions::eval(x)? else {
                    return Ok(None);
                };
                if h <= c {
                    bits |= 1 << i;
                }
            }
            bits
        }
        _ => bail!("invalid subspace"),
    }))
}

// A point's signature records its subbasic opens. Insert each selected
// point by merging every earlier class containing a comparable signature.
pub(crate) fn classes(n: usize, gs: &[V], a: u32) -> Result<Vec<u32>> {
    let mut signatures = vec![0u32; n];
    for (k, g) in gs.iter().enumerate() {
        for i in indices(g, n)? {
            signatures[i] |= 1 << k;
        }
    }
    let mut blocks = vec![0; n];
    for (i, &x) in signatures.iter().enumerate() {
        let mut block = (1 << i) & a;
        if block == 0 {
            continue;
        }
        for (j, &y) in signatures[..i].iter().enumerate() {
            if x & y == x || x & y == y {
                block |= blocks[j];
            }
        }
        for (j, b) in blocks[..=i].iter_mut().enumerate() {
            if block & (1 << j) != 0 {
                *b = block;
            }
        }
    }
    Ok(blocks)
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("components", [s, a, qs @ ..]) = op(e)? else {
        bail!("missing subspace")
    };
    let (n, gs) = space(s)?;
    let Some(a) = selected(a, n)? else {
        return Ok(vec![]);
    };
    let blocks = classes(n, gs, a)?;
    let roots = (0..n)
        .filter(|&i| blocks[i].trailing_zeros() as usize == i)
        .collect::<Vec<_>>();
    let scalar = |i: usize| Some(Fraction(Z::from(i), Z::one()));
    let mut out = vec![];
    for q in qs {
        match op(q)? {
            ("connected", []) => out.push(scalar(usize::from(roots.len() <= 1))),
            ("same", [x, y]) => {
                let block = blocks[point(x, n)?];
                out.push(scalar(usize::from(block & (1 << point(y, n)?) != 0)));
            }
            ("clopen", [u]) => {
                let bits = mask(u, n)?;
                let valid =
                    bits & !a == 0 && blocks.iter().all(|&b| b & bits == 0 || b & !bits == 0);
                out.push(scalar(usize::from(valid)));
            }
            ("component", [x]) => {
                let block = blocks[point(x, n)?];
                out.extend((0..n).filter(|&j| block & (1 << j) != 0).map(scalar));
            }
            ("representatives", []) => out.extend(roots.iter().copied().map(scalar)),
            ("sizes", []) => out.extend(
                roots
                    .iter()
                    .map(|&i| scalar(blocks[i].count_ones() as usize)),
            ),
            ("componentcount", []) => out.push(scalar(roots.len())),
            ("clopencount", []) => out.push(Some(Fraction(Z::one() << roots.len(), Z::one()))),
            _ => bail!("invalid component query"),
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests;
