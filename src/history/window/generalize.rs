//! Broaden the family and its witnesses together. All arithmetic here is
//! proposal generation. Lean independently checks the larger links,
//! embeddings, projections, repetition parameters and separating pairs.
use super::*;

fn repeat(x: &Line, y: &Line) -> Result<Option<(V, String)>> {
    let g = x.stride.gcd(&y.stride);
    let gap = &x.base - &y.base;
    if !gap.is_multiple_of(&g) {
        return Ok(None);
    }
    let a = &x.stride / &g;
    let b = &y.stride / &g;
    let c = gap / &g;
    let inv = a.modinv(&b).context("missing normalized inverse")?;
    Ok(Some((
        j!({"unit":g.to_string(),"left":a.to_string(),"right":b.to_string(),
            "delta":c.to_string(),"inverse":inv.to_string()}),
        format!("some ⟨{g},{a},{b},{c},{inv}⟩"),
    )))
}

fn projection(x: &Line, i: u32) -> Option<Line> {
    let stride = &x.stride >> i;
    if !limits::lift_parity(i, (&x.base % 4u32).to_u32()?) || stride.is_even() || x.base >= x.stride
    {
        return None;
    }
    Some(Line {
        base: &x.base % &stride,
        stride,
    })
}

fn widen(p: &Line, rule: &Rule, collatz: bool) -> Result<(V, String)> {
    let i = rule.i;
    let j = rule.j;
    let mut x = Line {
        base: &p.base + &p.stride * &rule.index.base,
        stride: &p.stride * &rule.index.stride,
    };
    let mut y = rule.smaller.clone();
    let factor = (&x.stride >> i).gcd(&(&y.stride >> j));
    x.stride /= &factor;
    y.stride /= &factor;
    let mut offset = (&y.base - 1u32) / &y.stride;
    if x.stride > y.stride {
        offset = offset.min((&x.base - &y.base - 1u32) / (&x.stride - &y.stride));
    }
    x.base -= &offset * &x.stride;
    y.base -= &offset * &y.stride;
    let mut answer = j!({"source":x.pair(),"smaller":y.pair(),
        "embed":[offset.to_string(),factor.to_string()]});
    let mut reps = "none".to_string();
    if let Some((v, t)) = repeat(&x, &y)? {
        answer["repeat"] = v;
        reps = t;
    }
    let mut proj = "none".to_string();
    if let Some(line) = collatz.then(|| projection(&x, i)).flatten() {
        answer["ordinary"] = line.pair();
        proj = format!("some {}", line.emit());
    }
    let term = format!(
        "⟨⟨{},{i},{},{j}⟩,{offset},{factor},{reps},{proj}⟩",
        x.emit(),
        y.emit()
    );
    Ok((answer, term))
}

// The rows are already disjoint. Folding every complete sibling set
// bottom up keeps the proof proportional to the table, not the period.
fn collapse(rows: &[Line], radix: u32) -> Vec<Line> {
    let mut layers: Map<BigUint, Set<BigUint>> = Map::new();
    for row in rows {
        layers
            .entry(row.stride.clone())
            .or_default()
            .insert(row.base.clone());
    }
    let mut out = vec![];
    while let Some((stride, mut residues)) = layers.pop_last() {
        if stride.is_one() {
            out.push(Line {
                base: BigUint::zero(),
                stride,
            });
            break;
        }
        let parent = &stride / radix;
        while let Some(base) = residues.pop_first() {
            if base < parent && (1..radix).all(|j| residues.contains(&(&base + &parent * j))) {
                for j in 1..radix {
                    residues.remove(&(&base + &parent * j));
                }
                layers.entry(parent.clone()).or_default().insert(base);
            } else {
                out.push(Line {
                    base,
                    stride: stride.clone(),
                });
            }
        }
    }
    out.reverse();
    out
}

fn precision(rows: Vec<Line>, radix: u32, powers: bool) -> Result<(V, String)> {
    let (period, _, fine) = census(rows);
    let coarse = collapse(&fine, radix);
    let stride = coarse
        .last()
        .map(|l| l.stride.clone())
        .unwrap_or_else(BigUint::one);
    let mut depth = 0;
    let mut m = BigUint::one();
    while m < stride {
        m *= radix;
        depth += 1;
    }
    ensure!(m == stride, "invalid address lattice");
    let mut x = BigUint::zero();
    let mut answer = j!({"radix":radix,"digits":depth,"modulus":stride.to_string(),
       "classes":coarse.iter().map(Line::pair).collect::<Vec<_>>()});
    if depth > 0 {
        let step = &stride / radix;
        let row = coarse
            .iter()
            .filter(|l| l.stride == stride)
            .find(|l| {
                let neighbor = &l.base + &step;
                !coarse.iter().any(|r| &neighbor % &r.stride == r.base)
            })
            .context("missing separating pair")?;
        x = row.base.clone();
        answer["twins"] = j!([x.to_string(), (&x + step).to_string()]);
    }
    let via = if powers {
        "Precision.powers input"
    } else {
        "Precision.line lines"
    };
    let rows = if powers {
        "PowerWindow.pieces addresses"
    } else {
        "rules.map Rule.index"
    };
    let proof = format!(
        r#"def classes : List Links.Line := [{}]
set_option maxHeartbeats 4000000 in
theorem compressed : Precision.exactDepth ({rows}) [{}] classes {period} {radix} {depth} {x} :=
  by decide +kernel
theorem precision : Precision.sharp answerSpec {radix} {depth} {x} :=
  Precision.certify ({via}) compressed
theorem reindex {{X : Type}} (observe : X → Nat) :
    let q := allOf (fun u => PowerWindow.belongs classes (observe u))
    Released (allOf (fun u => answerSpec (observe u))) q q.problem q.feasible :=
  release (fun u => Precision.compressed ({via}) compressed (observe u))"#,
        terms(&coarse),
        terms(&fine)
    );
    Ok((answer, proof))
}

pub(super) fn extend(
    plan: &Window,
    p: &Line,
    powers: bool,
    rows: Vec<Line>,
) -> Result<(V, String)> {
    let mut extensions = vec![];
    let mut terms = vec![];
    for r in &plan.rules {
        let (v, t) = widen(p, r, plan.mul == 3 && plan.add == 1)?;
        extensions.push(v);
        terms.push(t);
    }
    let (minimal, depth) = precision(rows, if plan.mul == 9 { 3 } else { plan.mul }, powers)?;
    let table = terms.join(",\n");
    let body = format!(
        r#"
def growth : List Generalize.Growth := [{table}]
set_option maxHeartbeats 4000000 in
theorem enlarged : Generalize.check f p rules growth := by decide +kernel
theorem generalized : ∀ g ∈ growth, Generalize.book f g := Generalize.verified enlarged
theorem transport {{r : Rule}} (m : r ∈ rules) :
    ∃ g ∈ growth, ∀ k, (r.link p).source.atK k=g.wide.source.atK (g.offset+g.factor*k) ∧
      (r.link p).smaller.atK k=g.wide.smaller.atK (g.offset+g.factor*k) := by
  obtain ⟨g,h,w⟩ := Generalize.extend enlarged m
  exact ⟨g,h,Generalize.transport w⟩
theorem broader {{P : Nat → Prop}} (inv : Links.Invariant f P) :
    (∀ n, 0<n → P n) ↔ ∀ n, 0<n → ¬ Generalize.used growth n → P n :=
  (Generalize.reduction inv enlarged).reduce
{depth}
"#
    );
    Ok((j!({"extensions":extensions,"precision":minimal}), body))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn disjoint_covers_merge_recursively() -> Result<()> {
        for radix in [3u32, 5, 7] {
            let square = radix * radix;
            let rows = (0..square)
                .map(|k| Line {
                    base: (1 + k * radix).into(),
                    stride: (radix * square).into(),
                })
                .collect::<Vec<_>>();
            let (all, _) = precision(rows.clone(), radix, false)?;
            assert_eq!(all["digits"], 1);
            assert_eq!(all["classes"], j!([["1", radix.to_string()]]));
            let (partial, _) = precision(rows[1..].to_vec(), radix, false)?;
            assert_eq!(partial["digits"], 3);
        }
        Ok(())
    }
}
