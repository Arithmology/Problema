//! Decode a result. This layer does not run search or verify certificates.
use super::*;
use fractions::Fraction;
use linear::Interval;

/// Read Nietslov's `answer` field for this question. The caller must first
/// verify its certificate against `manifest(problem)`. A null return means
/// a completed calculation refutes the question's promise. An absent or
/// unknown result is an error, never a refutation.
pub fn manifest_answer(p: &V, a: &V) -> Result<V> {
    external(p)?;
    let model = Model::new(p, false)?;
    let ask = string(&p["ask"])?;
    let kind = string(&a["kind"])?;
    if matches!(model.kind, model::Kind::Ratio | model::Kind::Rational) || integer::square_image(p)?
    {
        let outside = kind == "cofinite" && model.kind == model::Kind::Ratio;
        ensure!(outside || kind == "image", "expected a rational image");
        let mut points = Set::new();
        for v in array(&a[if outside { "excluded" } else { "values" }])? {
            let s = string(v)?;
            let (n, d) = s.split_once('/').unwrap_or((s, "1"));
            points.insert(Fraction::new(n.parse()?, d.parse()?).context("invalid image value")?);
        }
        let s = ratios::Space { outside, points };
        return Ok(match ask {
            "count" | "classify" => size(ask, s.count()),
            "all" => s.listing(),
            "one" => s.first().map_or(V::Null, |x| x.pair()),
            "min" if !outside => s.points.first().map_or(V::Null, Fraction::pair),
            "max" if !outside => s.points.last().map_or(V::Null, Fraction::pair),
            "unique" if !outside && s.points.len() == 1 => {
                s.points.first().map_or(V::Null, Fraction::pair)
            }
            "prove-le" => truth(s.violates(fractions::eval(&p["bound"])?.as_ref()).is_none()),
            _ => V::Null,
        });
    }
    let s = space(p)?;
    if s.uses_mask(ask) {
        ensure!(kind == "value", "expected a solution mask");
        let mask = natural(&a["value"])?;
        let axes = collect(s.axes.iter().map(|(_, d)| values(d)))?;
        let n = axes
            .iter()
            .try_fold(1, |n, v| limits::volume(n, v.len()))
            .context("solution mask exceeds 4096 points")?;
        ensure!(mask.bits() <= n as u64, "mask outside domain");
        let selected = (0..n).filter(|i| mask.bit(*i as u64));
        if !s.cells.is_empty() {
            let cells: Vec<_> = selected.map(|i| s.cells[i].clone()).collect();
            return intervals(p, ask, &cells);
        }
        let mut rows = vec![];
        for mut i in selected {
            let mut coords = vec![];
            for axis in axes.iter().rev() {
                coords.push(axis[i % axis.len()]);
                i /= axis.len();
            }
            coords.reverse();
            rows.push(row(&model, &s, &coords)?);
        }
        if !s.period.is_empty() {
            return line(p, ask, &s.period, &rows);
        }
        if model.kind == model::Kind::Scalar {
            rows.insert(0, j!("set"));
        }
        return Ok(V::Array(rows));
    }
    if matches!(ask, "count" | "classify" | "prove" | "prove-le") {
        ensure!(kind == "count", "expected a count");
        let n = natural(&a["count"])?;
        return Ok(if ask.starts_with("prove") {
            truth(n.is_zero())
        } else {
            size(ask, value(n))
        });
    }
    // Only the finite optimizer goals reach this point. In particular
    // an empty product of two feasible sets cannot witness uniqueness.
    if kind == "empty" {
        return Ok(V::Null);
    }
    ensure!(kind == "extremum", "expected an optimizer");
    let prefix = if ask == "unique" {
        if !natural(&a["value"])?.is_zero() {
            return Ok(V::Null);
        }
        "l"
    } else {
        ""
    };
    let coords = collect(
        s.axes
            .iter()
            .map(|(x, _)| Ok(string(&a["example"][format!("{prefix}{x}")])?.parse()?)),
    )?;
    row(&model, &s, &coords)
}

pub(super) fn natural(v: &V) -> Result<Z> {
    let n = string(v)?.parse::<Z>()?;
    ensure!(!n.is_negative(), "expected nonnegative integer");
    Ok(n)
}
fn truth(b: bool) -> V {
    if b { j!(true) } else { V::Null }
}
fn size(ask: &str, n: V) -> V {
    if ask == "count" {
        n
    } else if n == "infinite" {
        j!("unbounded")
    } else if n == 0 {
        j!("empty")
    } else if n == 1 {
        j!("singleton")
    } else {
        j!("boundedMany")
    }
}

fn row(m: &Model, s: &Space, coords: &[i64]) -> Result<V> {
    if m.kind == model::Kind::Scalar {
        return Ok(j!(coords[0]));
    }
    let mut r = j!({});
    if m.kind == model::Kind::System {
        for (k, v) in m.vars.keys().zip(coords) {
            r[k] = j!(v)
        }
    } else {
        for (i, ((name, src), v)) in m.axes.iter().zip(coords).enumerate() {
            r[name] = if m.kind == model::Kind::Logic {
                ensure!((0..=1).contains(v), "invalid membership bit");
                j!(*v == 1)
            } else {
                let domain = values(&s.axes[i].1)?;
                let k = domain
                    .iter()
                    .position(|x| x == v)
                    .context("value outside domain")?;
                src.get(k).context("missing source coordinate")?.clone()
            };
        }
    }
    Ok(if let Some(layout) = &m.sets {
        layout.decode(&r)
    } else {
        r
    })
}

fn intervals(p: &V, ask: &str, cells: &[Interval]) -> Result<V> {
    let low = cells.first().and_then(|c| c.lo.as_ref());
    let high = cells.last().and_then(|c| c.hi.as_ref());
    Ok(match ask {
        "count" | "classify" => size(ask, unions::count(cells)),
        // Match the certified listing: points for an equation, maximal runs otherwise.
        "all"
            if generate::sparse(&p["where"])
                && cells.iter().all(|c| c.lo.is_some() && c.lo == c.hi) =>
        {
            let points = cells.iter().map(|c| linear::optional(&c.lo));
            V::Array(std::iter::once(j!("set")).chain(points).collect())
        }
        "all" => unions::all(&unions::join(cells.to_vec(), vec![])),
        "one" => cells
            .first()
            .and_then(Interval::first)
            .map_or(V::Null, value),
        "min" => low.map_or(V::Null, value),
        "max" => high.map_or(V::Null, value),
        "unique" if low == high => low.map_or(V::Null, value),
        "prove-le" => {
            let bound = int(&p["bound"])?;
            truth(cells.is_empty() || high.is_some_and(|x| x <= &bound))
        }
        _ => V::Null,
    })
}

fn line(p: &V, ask: &str, step: &Map<String, Z>, rows: &[V]) -> Result<V> {
    ensure!(rows.len() <= 1, "invalid periodic representatives");
    let Some(origin) = rows.first() else {
        return Ok(match ask {
            "count" | "classify" => size(ask, j!(0)),
            "all" => j!([]),
            "prove" => j!(true),
            _ => V::Null,
        });
    };
    let slope = |f: linear::Form| {
        f.iter()
            .filter_map(|(k, c)| match k {
                linear::Key::Variable(x) => Some(c * &step[x]),
                _ => None,
            })
            .sum::<Z>()
    };
    Ok(match ask {
        "count" | "classify" => size(ask, j!("infinite")),
        "all" => {
            j!({"origin":origin,"step":step.iter().map(|(k,z)|(k.clone(),value(z))).collect::<Map<_,_>>(),"lower":null,"upper":null})
        }
        "one" => origin.clone(),
        "min" | "max" if slope(linear::affine(&p["cost"])?).is_zero() => origin.clone(),
        "prove" => truth(
            linear::bounds(&p["claim"])?
                .into_iter()
                .all(|f| slope(f).is_zero())
                && generate::evaluate(&p["claim"], origin)? == true,
        ),
        _ => V::Null,
    })
}
