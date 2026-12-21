//! Rational plane geometry. The candidate works with homogeneous integer
//! triples, the checker with affine equations over Lean's exact rationals.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined rational results in the coordinate plane. A line satisfies ax + by = c. Intersections require a unique point. Circle arguments are squared radii. Incidence gives 1 if true and 0 if false.";
pub(crate) const OPERATORS: &[&str] = &[
    "coordinate",
    "xy",
    "midpoint",
    "intersection",
    "foot",
    "line",
    "through",
    "bisector",
    "radical",
    "abscissa",
    "ordinate",
    "distancesquared",
    "incident",
    "oncircle",
];

// The grammar has fixed construction depth. Bound the total size of
// the scalar expressions separately, including parameters and guards.
#[derive(Default)]
struct Compiler {
    nodes: usize,
}

impl Compiler {
    fn scalar(&mut self, e: &V) -> Result<String> {
        let mut size = 0;
        let term = fractions::term(e, 1, &mut size)?;
        self.nodes += size;
        ensure!(self.nodes <= 256, "coordinate expressions too large");
        Ok(format!("{term}.eval"))
    }

    fn pair(&mut self, e: &V) -> Result<String> {
        let ("xy", [x, y]) = op(e)? else {
            bail!("expected a coordinate pair")
        };
        Ok(format!(
            "(Coordinate.xy {} {})",
            self.scalar(x)?,
            self.scalar(y)?
        ))
    }

    fn locus(&mut self, e: &V) -> Result<String> {
        Ok(match op(e)? {
            ("line", [a, b, c]) => format!(
                "(Coordinate.line {} {} {})",
                self.scalar(a)?,
                self.scalar(b)?,
                self.scalar(c)?
            ),
            (tag @ ("through" | "bisector"), [p, q]) => {
                format!("(Coordinate.{tag} {} {})", self.pair(p)?, self.pair(q)?)
            }
            ("radical", [p, r, q, s]) => format!(
                "(Coordinate.radical {} {} {} {})",
                self.pair(p)?,
                self.scalar(r)?,
                self.pair(q)?,
                self.scalar(s)?
            ),
            _ => bail!("invalid affine locus"),
        })
    }

    fn point(&mut self, e: &V) -> Result<String> {
        Ok(match op(e)? {
            ("xy", _) => format!("(.given {})", self.pair(e)?),
            ("midpoint", [p, q]) => format!("(.midpoint {} {})", self.pair(p)?, self.pair(q)?),
            ("intersection", [l, m]) => {
                format!("(.intersection {} {})", self.locus(l)?, self.locus(m)?)
            }
            ("foot", [p, l]) => format!("(.foot {} {})", self.pair(p)?, self.locus(l)?),
            _ => bail!("invalid point construction"),
        })
    }

    fn query(&mut self, e: &V) -> Result<String> {
        Ok(match op(e)? {
            (tag @ ("abscissa" | "ordinate"), [p]) => format!("(.{tag} {})", self.point(p)?),
            ("distancesquared", [p, q]) => {
                format!("(.distancesquared {} {})", self.point(p)?, self.point(q)?)
            }
            ("incident", [p, l]) => format!("(.incident {} {})", self.point(p)?, self.locus(l)?),
            ("oncircle", [p, q, r]) => format!(
                "(.oncircle {} {} {})",
                self.point(p)?,
                self.point(q)?,
                self.scalar(r)?
            ),
            _ => bail!("invalid coordinate query"),
        })
    }
}

fn queries(e: &V) -> Result<&[V]> {
    let ("coordinate", qs) = op(e)? else {
        bail!("expected coordinate queries")
    };
    ensure!(qs.len() <= 64, "at most 64 coordinate queries");
    Ok(qs)
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let mut compiler = Compiler::default();
    let qs = collect(queries(e)?.iter().map(|q| compiler.query(q)))?;
    Ok(format!("(Coordinate.solve [{}])", qs.join(", ")))
}

// Re-read the decoded wording independently. Expand a bisector to
// equality of squared distances by setting both offsets to zero.
pub(crate) fn reading(e: &V) -> Result<String> {
    use reference::fraction;

    fn point(v: &V) -> Result<String> {
        let ("xy", [x, y]) = op(v)? else {
            bail!("invalid coordinates")
        };
        Ok(format!(
            "({}.bind (fun x => {}.map (fun y => (x,y))))",
            fraction(x)?,
            fraction(y)?
        ))
    }

    fn equation(v: &V) -> Result<String> {
        Ok(match op(v)? {
            ("through", [a, b]) => format!("(Coordinate.through {} {})", point(a)?, point(b)?),
            ("bisector", [a, b]) => format!(
                "(Coordinate.radical {} (some 0) {} (some 0))",
                point(a)?,
                point(b)?
            ),
            ("radical", [a, x, b, y]) => format!(
                "(Coordinate.radical {} {} {} {})",
                point(a)?,
                fraction(x)?,
                point(b)?,
                fraction(y)?
            ),
            ("line", [x, y, z]) => format!(
                "(Coordinate.line {} {} {})",
                fraction(x)?,
                fraction(y)?,
                fraction(z)?
            ),
            _ => bail!("invalid equation"),
        })
    }

    fn construct(v: &V) -> Result<String> {
        Ok(match op(v)? {
            ("intersection", [a, b]) => {
                format!("(.intersection {} {})", equation(a)?, equation(b)?)
            }
            ("foot", [a, b]) => format!("(.foot {} {})", point(a)?, equation(b)?),
            ("midpoint", [a, b]) => format!("(.midpoint {} {})", point(a)?, point(b)?),
            ("xy", _) => format!("(.given {})", point(v)?),
            _ => bail!("invalid construction"),
        })
    }

    let mut readings = Vec::new();
    for q in queries(e)? {
        readings.push(match op(q)? {
            ("abscissa", [v]) => format!("(.abscissa {})", construct(v)?),
            ("ordinate", [v]) => format!("(.ordinate {})", construct(v)?),
            ("incident", [v, l]) => format!("(.incident {} {})", construct(v)?, equation(l)?),
            ("oncircle", [v, c, r]) => format!(
                "(.oncircle {} {} {})",
                construct(v)?,
                construct(c)?,
                fraction(r)?
            ),
            ("distancesquared", [a, b]) => {
                format!("(.distancesquared {} {})", construct(a)?, construct(b)?)
            }
            _ => bail!("invalid coordinate observation"),
        });
    }
    Ok(format!("(Coordinate.reading [{}])", readings.join(", ")))
}

// A point (X,Y,W) has coordinates X/W and Y/W. A line (A,B,C)
// means AX+BY+CW=0. The cross product performs both join and meet.
type Triple = [Z; 3];

fn cross([x, y, w]: Triple, [u, v, t]: Triple) -> Triple {
    [&y * &t - &w * &v, &w * &u - &x * &t, x * v - y * u]
}

pub(crate) fn pair(e: &V) -> Result<Option<Triple>> {
    let ("xy", [x, y]) = op(e)? else {
        bail!("invalid point")
    };
    Ok(fractions::eval(x)?
        .zip(fractions::eval(y)?)
        .map(|(x, y)| [x.0 * &y.1, y.0 * &x.1, x.1 * y.1]))
}

// Power of a point with the common quadratic part omitted. Each
// coefficient has the same denominator, so subtraction stays integral.
fn power(p: &V, radius: Option<&V>) -> Result<Option<(Triple, Z)>> {
    let r = match radius {
        None => Some(Fraction(Z::zero(), Z::one())),
        Some(v) => fractions::eval(v)?,
    };
    Ok(pair(p)?.zip(r).map(|([x, y, w], r)| {
        let factor = -2 * &w * &r.1;
        let c = (&x * &x + &y * &y) * &r.1 - &w * &w * r.0;
        ([x * &factor, y * factor, c], &w * &w * r.1)
    }))
}

fn axis(p: &V, r: Option<&V>, q: &V, s: Option<&V>) -> Result<Option<Triple>> {
    Ok(power(p, r)?
        .zip(power(q, s)?)
        .map(|(([a, b, c], d), ([u, v, w], t))| [a * &t - u * &d, b * &t - v * &d, c * t - w * d]))
}

pub(crate) fn locus(e: &V) -> Result<Option<Triple>> {
    Ok(match op(e)? {
        ("line", [a, b, c]) => {
            let (Some(a), Some(b), Some(c)) = (
                fractions::eval(a)?,
                fractions::eval(b)?,
                fractions::eval(c)?,
            ) else {
                return Ok(None);
            };
            Some([a.0 * &b.1 * &c.1, b.0 * &a.1 * c.1, -c.0 * a.1 * b.1])
        }
        ("through", [p, q]) => pair(p)?.zip(pair(q)?).map(|(p, q)| cross(p, q)),
        ("bisector", [p, q]) => axis(p, None, q, None)?,
        ("radical", [p, r, q, s]) => axis(p, Some(r), q, Some(s))?,
        _ => bail!("invalid locus"),
    })
}

pub(crate) fn construct(e: &V) -> Result<Option<Triple>> {
    Ok(match op(e)? {
        ("xy", _) => pair(e)?,
        ("midpoint", [p, q]) => pair(p)?
            .zip(pair(q)?)
            .map(|([x, y, w], [u, v, t])| [x * &t + u * &w, y * &t + v * &w, 2 * w * t]),
        ("intersection", [l, m]) => locus(l)?
            .zip(locus(m)?)
            .map(|(l, m)| cross(l, m))
            .filter(|p| !p[2].is_zero()),
        ("foot", [p, l]) => pair(p)?.zip(locus(l)?).and_then(|([x, y, w], [a, b, c])| {
            if a.is_zero() && b.is_zero() {
                return c.is_zero().then_some([x, y, w]);
            }
            let perpendicular = [&b * &w, -&a * w, &a * y - &b * x];
            Some(cross([a, b, c], perpendicular))
        }),
        _ => bail!("invalid construction"),
    })
}

fn distance(p: &V, q: &V) -> Result<Option<Fraction>> {
    Ok(construct(p)?
        .zip(construct(q)?)
        .and_then(|([x, y, w], [u, v, t])| {
            let dx = x * &t - u * &w;
            let dy = y * &t - v * &w;
            Fraction::new(&dx * &dx + &dy * &dy, &w * &w * &t * &t)
        }))
}

fn observation(q: &V) -> Result<Option<Fraction>> {
    let indicator = |b: bool| Fraction(Z::from(u8::from(b)), Z::one());
    let result = match op(q)? {
        ("abscissa", [p]) => construct(p)?.and_then(|[x, _, w]| Fraction::new(x, w)),
        ("ordinate", [p]) => construct(p)?.and_then(|[_, y, w]| Fraction::new(y, w)),
        ("distancesquared", [p, q]) => distance(p, q)?,
        ("incident", [p, l]) => construct(p)?
            .zip(locus(l)?)
            .map(|([x, y, w], [a, b, c])| indicator((x * a + y * b + w * c).is_zero())),
        ("oncircle", [p, c, r]) => distance(p, c)?
            .zip(fractions::eval(r)?)
            .map(|(d, r)| indicator(d == r)),
        _ => bail!("invalid coordinate query"),
    };
    if let Some(q) = &result {
        ensure!(
            q.0.bits() <= 8192 && q.1.bits() <= 8192,
            "coordinate result too large"
        );
    }
    Ok(result)
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    collect(queries(e)?.iter().map(observation))
}

#[cfg(test)]
mod tests;
