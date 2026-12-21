//! Triangle measurements. Candidates use integer quadrances on a common
//! grid. Lean checks the signed projections and normalizes both rays jointly.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined rational triangle measurements. Number vertices from zero. Measure the interior angle and altitude at the indexed vertex and the side opposite it. Quadrance is squared length and spread is squared sine. Counterclockwise area is positive. All coordinates must be defined. Angles require nonzero rays, altitudes require a nonzero base and circumradii require a unique center. Omit irrational results and zero divisors.";
pub(crate) const OPERATORS: &[&str] = &[
    "triangles",
    "triangle",
    "xy",
    "side",
    "quadrance",
    "sine",
    "cosine",
    "tangent",
    "cotangent",
    "spread",
    "cosinesquared",
    "altitude",
    "altitudesquared",
    "signedarea",
    "area",
    "circumradius",
    "circumradiussquared",
];

fn input(e: &V) -> Result<([&V; 3], &[V])> {
    let ("triangles", [t, qs @ ..]) = op(e)? else {
        bail!("expected a triangle and measurements")
    };
    let ("triangle", [a, b, c]) = op(t)? else {
        bail!("expected three ordered vertices")
    };
    ensure!(qs.len() <= 64, "at most 64 triangle measurements");
    Ok(([a, b, c], qs))
}

fn xy(p: &V) -> Result<[&V; 2]> {
    let ("xy", [x, y]) = op(p)? else {
        bail!("expected two coordinates")
    };
    Ok([x, y])
}

fn vertex(v: &V) -> Result<usize> {
    match v.as_u64() {
        Some(i @ 0..=2) => Ok(i as usize),
        _ => bail!("expected a fixed vertex from 0 to 2"),
    }
}

pub(crate) fn query(q: &V) -> Result<(&str, usize)> {
    match op(q)? {
        (tag @ ("area" | "signedarea" | "circumradius" | "circumradiussquared"), []) => {
            Ok((tag, 0))
        }
        (
            tag @ ("side" | "quadrance" | "sine" | "cosine" | "tangent" | "cotangent" | "spread"
            | "cosinesquared" | "altitude" | "altitudesquared"),
            [i],
        ) => Ok((tag, vertex(i)?)),
        _ => bail!("invalid triangle measurement"),
    }
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let (points, qs) = input(e)?;
    let mut size = 0;
    let ps = collect(points.into_iter().map(|p| {
        let [x, y] = xy(p)?;
        let x = fractions::term(x, 1, &mut size)?;
        let y = fractions::term(y, 1, &mut size)?;
        Ok(format!("(Coordinate.xy {x}.eval {y}.eval)"))
    }))?;
    let measures = collect(qs.iter().map(|q| {
        let (tag, i) = query(q)?;
        Ok(format!("⟨{i},.{tag}⟩"))
    }))?;
    Ok(format!(
        "(Triangle.solve (Triangle.vertices {}) [{}])",
        ps.join(" "),
        measures.join(", ")
    ))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    let ([a, b, c], qs) = input(e)?;
    let point = |p| -> Result<String> {
        let [x, y] = xy(p)?;
        Ok(format!(
            "(Coordinate.xy {} {})",
            reference::fraction(x)?,
            reference::fraction(y)?
        ))
    };
    let mut measures = vec![];
    for q in qs {
        let (tag, i) = match op(q)? {
            ("signedarea", []) => ("signedarea", 0),
            ("area", []) => ("area", 0),
            ("circumradius", []) => ("circumradius", 0),
            ("circumradiussquared", []) => ("circumradiussquared", 0),
            (tag, [i])
                if matches!(
                    tag,
                    "sine"
                        | "cosine"
                        | "spread"
                        | "cosinesquared"
                        | "tangent"
                        | "cotangent"
                        | "altitude"
                        | "altitudesquared"
                        | "side"
                        | "quadrance"
                ) =>
            {
                (tag, vertex(i)?)
            }
            _ => bail!("invalid triangle query"),
        };
        measures.push(format!("(Triangle.Query.mk ⟨{i}, by decide⟩ .{tag})"));
    }
    Ok(format!(
        "(Triangle.reading (Triangle.vertices {} {} {}) [{}])",
        point(a)?,
        point(b)?,
        point(c)?,
        measures.join(", ")
    ))
}

// Check a rational square only after reduction. For example, sin and cos
// can both be rational even if neither adjacent side has rational length.
fn root(value: Option<Fraction>) -> Option<Fraction> {
    let Fraction(n, d) = value?;
    let (a, b) = (n.sqrt(), d.sqrt());
    (&a * &a == n && &b * &b == d).then_some(Fraction(a, b))
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let (points, qs) = input(e)?;
    let queries = collect(qs.iter().map(query))?;
    let mut coords = Vec::new();
    let mut w = Z::one();
    for p in points {
        for v in xy(p)? {
            let Some(f) = fractions::eval(v)? else {
                return Ok(vec![None; qs.len()]);
            };
            w = w.lcm(&f.1);
            coords.push(f);
        }
    }
    let grid = coords
        .into_iter()
        .map(|v| v.0 * (&w / v.1))
        .collect::<Vec<_>>();
    let x = |i: usize| &grid[2 * i];
    let y = |i: usize| &grid[2 * i + 1];
    let sq = |n: Z| &n * &n;
    let q = [0, 1, 2].map(|i| {
        let (j, k) = ((i + 1) % 3, (i + 2) % 3);
        sq(x(j) - x(k)) + sq(y(j) - y(k))
    });
    let det: Z = (0..3)
        .map(|i| x(i) * (y((i + 1) % 3) - y((i + 2) % 3)))
        .sum();
    let area = det.abs();
    let unit = sq(w);
    collect(queries.into_iter().map(|(tag, i)| {
        let a = &q[i];
        let (b, c) = (&q[(i + 1) % 3], &q[(i + 2) % 3]);
        let k = b + c - a;
        let result = match tag {
            "side" | "quadrance" => Fraction::new(a.clone(), unit.clone()),
            "signedarea" => Fraction::new(det.clone(), &unit * 2),
            "area" => Fraction::new(area.clone(), &unit * 2),
            "tangent" => Fraction::new(&area * 2, k.clone()),
            "cotangent" => Fraction::new(k.clone(), &area * 2),
            "sine" | "spread" => Fraction::new(&area * &area, b * c),
            "cosine" | "cosinesquared" => Fraction::new(&k * &k, b * c * 4),
            "altitude" | "altitudesquared" => Fraction::new(&area * &area, a * &unit),
            "circumradius" | "circumradiussquared" => {
                Fraction::new(a * b * c, &area * &area * &unit * 4)
            }
            _ => bail!("invalid measurement"),
        };
        let value = match tag {
            "cosine" if k.is_negative() => root(result).map(|r| Fraction(-r.0, r.1)),
            "side" | "sine" | "cosine" | "altitude" | "circumradius" => root(result),
            _ => result,
        };
        if let Some(f) = &value {
            ensure!(
                f.0.bits() <= 8192 && f.1.bits() <= 8192,
                "triangle result too large"
            );
        }
        Ok(value)
    }))
}

#[cfg(test)]
mod tests;
