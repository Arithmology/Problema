//! Optional decomposition before search. Every part is an ordinary v1
//! declaration. No part depends on any discovery or answer.
use super::*;

enum Join {
    Single,
    Image,
    Count,
    Mask(Vec<usize>),
}

// One machine word of listing bits, or at most the default v1 search
// budget in primary assignments. Auxiliary gates remain functional.
const WORD: usize = u64::BITS as usize;
const POINTS: usize = 16_384;
const PAGES: usize = limits::STATES / WORD;

fn plan(p: &V) -> Result<(Vec<V>, Join)> {
    external(p)?;
    Model::new(p, false)?;
    let single = || Ok((vec![declaration(p)?], Join::Single));
    let e = &p["where"];
    if fractions::finite(e) {
        // Split a product only when every factor is a scalar equation or
        // supplies a complete union of one-coordinate polynomial systems.
        let mut vars = j!({"x":"rational"});
        let registered::Factors {
            factors: fs,
            definitions,
            condition,
            given,
            equations,
        } = rational::factors(e, &mut vars)?;
        let implicit = |f: &registered::Factor| f.branches.is_empty();
        if (fs.len() < 2 && fs.iter().all(implicit))
            || (obj(&vars)?.len() != 1 && fs.iter().any(implicit))
            || !equations.is_empty()
        {
            return single();
        }
        let mut docs = vec![];
        let mut bytes = 0;
        for f in fs {
            let mut branches = f.branches;
            if branches.is_empty() {
                let condition = condition.iter().filter(|_| f.conditional);
                let equations = [&f.residual].into_iter().chain(condition);
                branches.push(registered::Branch::new(
                    equations.map(|r| format!("{r}=0")).collect(),
                ));
            }
            for b in branches {
                let mut doc = j!({"version":1,"unknowns":{(b.coordinate):"rational"},"constraints":b.constraints,"goal":{"image":b.image}});
                if !definitions.is_empty() {
                    doc["definitions"] = definitions.clone().into();
                }
                if !given.is_empty() {
                    doc["given"] = given.clone().into();
                }
                bytes += serde_json::to_vec(&doc)?.len();
                ensure!(bytes <= 2_097_152, "manifest parts exceed 2 MiB");
                docs.push(doc);
            }
        }
        return Ok((docs, Join::Image));
    }
    if e[0] == "ratios" || integer::square_image(p)? {
        return single();
    }
    let ask = string(&p["ask"])?;
    let mut s = space(p)?;
    let mask = s.uses_mask(ask);
    if !mask && !matches!(ask, "count" | "classify" | "prove" | "prove-le") {
        return single();
    }
    if mask {
        // Keep the source listing bound even when each page would fit.
        s.axes.iter().try_fold(1, |n, (_, domain)| {
            limits::volume(n, values(domain)?.len()).context("solution mask exceeds 4096 points")
        })?;
    }
    let limit = if mask { WORD } else { POINTS };
    // Preserve the longest full suffix. Every page fixes the preceding
    // coordinates and slices one axis in its original order.
    let mut suffix = 1;
    let mut pivot = None;
    for (i, (_, domain)) in s.axes.iter().enumerate().rev() {
        let Ok(axis) = values(domain) else {
            return single();
        };
        if axis.len() > limit / suffix {
            pivot = Some((i, axis));
            break;
        }
        suffix *= axis.len();
    }
    let Some((i, axis)) = pivot else {
        return single();
    };
    let chunk = limit / suffix;
    let chunks = axis.len().div_ceil(chunk);
    let mut pages = chunks;
    let mut prefix = vec![];
    for (_, domain) in &s.axes[..i] {
        let Ok(axis) = values(domain) else {
            return single();
        };
        if axis.is_empty() || axis.len() > PAGES / pages {
            return single();
        }
        pages *= axis.len();
        prefix.push(axis);
    }
    if pages > PAGES {
        return single();
    }
    let range = s.axes[i].1.is_string();
    let mut docs = vec![];
    let mut sizes = vec![];
    let mut bytes = 0;
    for n in 0..pages / chunks {
        let mut rank = n;
        for ((_, domain), xs) in s.axes[..i].iter_mut().zip(&prefix).rev() {
            *domain = j!([xs[rank % xs.len()]]);
            rank /= xs.len();
        }
        for xs in axis.chunks(chunk) {
            s.axes[i].1 = if range {
                j!(format!("{}..{}", xs[0], xs[xs.len() - 1]))
            } else {
                j!(xs)
            };
            let page = s.document(ask)?;
            bytes += serde_json::to_vec(&page)?.len();
            ensure!(bytes <= 2_097_152, "manifest parts exceed 2 MiB");
            docs.push(page);
            sizes.push(xs.len() * suffix);
        }
    }
    Ok((docs, if mask { Join::Mask(sizes) } else { Join::Count }))
}

/// Return the ordered, exhaustive parts for a concrete question. A
/// nondecomposed question produces its ordinary manifest as a single part.
pub fn manifest_parts(problem: &V) -> Result<Vec<V>> {
    Ok(plan(problem)?.0)
}

/// Decode ordered {manifest, answer} pairs. As with manifest_answer, the
/// caller must verify every certificate against its own input first.
pub fn manifest_parts_answer(p: &V, records: &[V]) -> Result<V> {
    let (docs, join) = plan(p)?;
    ensure!(records.len() == docs.len(), "incomplete or extra parts");
    let mut images = vec![];
    let mut total = Z::zero();
    let mut offset = 0;
    for (i, (r, m)) in records.iter().zip(docs).enumerate() {
        external(r)?;
        ensure!(r["manifest"] == m, "wrong manifest for part {i}");
        let a = &r["answer"];
        match &join {
            Join::Single => return manifest_answer(p, a),
            Join::Image => {
                ensure!(a["kind"] == "image", "expected a finite image");
                images.extend_from_slice(array(&a["values"])?);
            }
            Join::Count => {
                ensure!(a["kind"] == "count", "expected a count");
                total += answer::natural(&a["count"])?;
            }
            Join::Mask(widths) => {
                ensure!(a["kind"] == "value", "expected a solution mask");
                let bits = answer::natural(&a["value"])?;
                ensure!(bits.bits() <= widths[i] as u64, "mask outside part");
                total |= bits << offset;
                offset += widths[i];
            }
        }
    }
    let a = match join {
        Join::Single => bail!("missing manifest"),
        Join::Image => j!({"kind":"image","values":images}),
        Join::Count => j!({"kind":"count","count":total.to_string()}),
        Join::Mask(_) => j!({"kind":"value","value":total.to_string()}),
    };
    manifest_answer(p, &a)
}
