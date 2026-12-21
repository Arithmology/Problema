//! Ordered triangles and Euclidean constructions in the rational plane.
//! Candidates use Gaussian integer quotients and common denominators.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined rational plane results. Compare triangles in vertex order, allowing reflections. Congruent and similar give 1 if true and 0 if false. Squared scale from first to second requires a unique value. Direct and opposite copies send the first edge to the given segment, both nonzero, and return the third vertex. Reflection requires a line and circumcenter requires a unique center.";
pub(crate) const OPERATORS: &[&str] = &[
    "plane",
    "triangle",
    "xy",
    "direct",
    "opposite",
    "reflect",
    "circumcenter",
    "abscissa",
    "ordinate",
    "distancesquared",
    "congruent",
    "similar",
    "scalesquared",
];

fn queries(e: &V) -> Result<&[V]> {
    let ("plane", qs) = op(e)? else {
        bail!("expected plane queries")
    };
    ensure!(qs.len() <= 32, "at most 32 plane queries");
    Ok(qs)
}

fn triangle(e: &V) -> Result<[&V; 3]> {
    let ("triangle", [a, b, c]) = op(e)? else {
        bail!("expected an ordered triangle")
    };
    Ok([a, b, c])
}

#[derive(Default)]
struct Compiler {
    nodes: usize,
}

impl Compiler {
    fn scalar(&mut self, e: &V) -> Result<String> {
        let mut size = 0;
        let t = fractions::term(e, 1, &mut size)?;
        self.nodes += size;
        ensure!(self.nodes <= 256, "plane expressions too large");
        Ok(format!("{t}.eval"))
    }

    fn points(&mut self, t: &V, depth: usize) -> Result<[String; 3]> {
        let [a, b, c] = triangle(t)?;
        Ok([
            self.point(a, depth)?,
            self.point(b, depth)?,
            self.point(c, depth)?,
        ])
    }

    fn point(&mut self, v: &V, depth: usize) -> Result<String> {
        ensure!(depth <= 3, "plane construction too deep");
        let d = depth + 1;
        Ok(match op(v)? {
            ("xy", [x, y]) => format!("(.given {} {})", self.scalar(x)?, self.scalar(y)?),
            ("circumcenter", [t]) => {
                let [a, b, c] = self.points(t, d)?;
                format!("(.circumcenter {a} {b} {c})")
            }
            ("reflect", [x, a, b]) => format!(
                "(.reflect {} {} {})",
                self.point(x, d)?,
                self.point(a, d)?,
                self.point(b, d)?
            ),
            (tag @ ("direct" | "opposite"), [t, p, q]) => {
                let rev = tag == "opposite";
                let [a, b, c] = self.points(t, d)?;
                format!(
                    "(.transfer {rev} {a} {b} {c} {} {})",
                    self.point(p, d)?,
                    self.point(q, d)?
                )
            }
            _ => bail!("invalid plane construction"),
        })
    }

    fn figure(&mut self, v: &V) -> Result<String> {
        let [a, b, c] = self.points(v, 0)?;
        Ok(format!("⟨{a},{b},{c}⟩"))
    }

    fn query(&mut self, q: &V) -> Result<String> {
        Ok(match op(q)? {
            (tag @ ("abscissa" | "ordinate"), [p]) => format!("(.{tag} {})", self.point(p, 0)?),
            ("distancesquared", [p, q]) => format!(
                "(.distancesquared {} {})",
                self.point(p, 0)?,
                self.point(q, 0)?
            ),
            (tag @ ("congruent" | "similar" | "scalesquared"), [t, u]) => {
                format!("(.{tag} {} {})", self.figure(t)?, self.figure(u)?)
            }
            _ => bail!("invalid plane query"),
        })
    }
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let mut compiler = Compiler::default();
    let qs = collect(queries(e)?.iter().map(|q| compiler.query(q)))?;
    Ok(format!("(Plane.solve [{}])", qs.join(", ")))
}

// Translate the decoded problem independently, interpreting partial rational
// expressions directly and spelling out the orientation of each copy.
pub(crate) fn reading(e: &V) -> Result<String> {
    fn point(v: &V, d: usize) -> Result<String> {
        ensure!(d <= 3, "plane construction too deep");
        let child = |x| point(x, d + 1);
        Ok(match op(v)? {
            ("xy", [x, y]) => format!(
                "(.given {} {})",
                reference::fraction(x)?,
                reference::fraction(y)?
            ),
            ("reflect", [p, u, v]) => {
                format!("(.reflect {} {} {})", child(p)?, child(u)?, child(v)?)
            }
            ("circumcenter", [t]) => {
                let [x, y, z] = triangle(t)?;
                format!("(.circumcenter {} {} {})", child(x)?, child(y)?, child(z)?)
            }
            ("direct", [t, p, q]) => copy(t, p, q, "false", d + 1)?,
            ("opposite", [t, p, q]) => copy(t, p, q, "true", d + 1)?,
            _ => bail!("invalid geometric operation"),
        })
    }

    fn copy(t: &V, p: &V, q: &V, rev: &str, d: usize) -> Result<String> {
        let [x, y, z] = triangle(t)?;
        Ok(format!(
            "(.transfer {rev} {} {} {} {} {})",
            point(x, d)?,
            point(y, d)?,
            point(z, d)?,
            point(p, d)?,
            point(q, d)?
        ))
    }

    fn figure(t: &V) -> Result<String> {
        let [x, y, z] = triangle(t)?;
        Ok(format!(
            "(Plane.Triple.mk {} {} {})",
            point(x, 0)?,
            point(y, 0)?,
            point(z, 0)?
        ))
    }

    let mut qs = Vec::new();
    for q in queries(e)? {
        qs.push(match op(q)? {
            ("congruent", [a, b]) => format!("(.congruent {} {})", figure(a)?, figure(b)?),
            ("similar", [a, b]) => format!("(.similar {} {})", figure(a)?, figure(b)?),
            ("scalesquared", [a, b]) => format!("(.scalesquared {} {})", figure(a)?, figure(b)?),
            ("distancesquared", [a, b]) => {
                format!("(.distancesquared {} {})", point(a, 0)?, point(b, 0)?)
            }
            ("abscissa", [x]) => format!("(.abscissa {})", point(x, 0)?),
            ("ordinate", [x]) => format!("(.ordinate {})", point(x, 0)?),
            _ => bail!("invalid plane observation"),
        });
    }
    Ok(format!("(Plane.reading [{}])", qs.join(", ")))
}

#[derive(PartialEq)]
pub(crate) struct Vector(pub(crate) Z, pub(crate) Z);

impl Vector {
    fn minus(&self, rhs: &Self) -> Self {
        Self(&self.0 - &rhs.0, &self.1 - &rhs.1)
    }

    fn norm(&self) -> Z {
        &self.0 * &self.0 + &self.1 * &self.1
    }

    fn times(&self, rhs: &Self) -> Self {
        Self(
            &self.0 * &rhs.0 - &self.1 * &rhs.1,
            &self.0 * &rhs.1 + &self.1 * &rhs.0,
        )
    }
}

// (x + iy) / w with positive common denominator.
pub(crate) struct Point(pub(crate) Vector, pub(crate) Z);

pub(crate) fn align<const N: usize>(points: [&Point; N]) -> ([Vector; N], Z) {
    let w = points.iter().fold(Z::one(), |s, p| s.lcm(&p.1));
    let vs = points.map(|Point(Vector(x, y), d)| {
        let f = &w / d;
        Vector(x * &f, y * f)
    });
    (vs, w)
}

fn offset(p: Vector, w: Z, v: Vector, d: Z) -> Option<Point> {
    if d.is_zero() {
        return None;
    }
    let x = p.0 * &d + v.0;
    let y = p.1 * &d + v.1;
    let den = w * d;
    let g = x.gcd(&y).gcd(&den) * den.signum();
    Some(Point(Vector(x / &g, y / &g), den / g))
}

fn transfer(rev: bool, a: &Point, b: &Point, c: &Point, p: &Point, q: &Point) -> Option<Point> {
    let ([a, b, c, p, q], w) = align([a, b, c, p, q]);
    if a == b || p == q {
        return None;
    }
    // Compute (c-a)/(b-a), conjugating that quotient for a reversed copy.
    let mut base = b.minus(&a);
    base.1 = -base.1;
    let mut z = c.minus(&a).times(&base);
    if rev {
        z.1 = -z.1;
    }
    let delta = q.minus(&p).times(&z);
    offset(p, w, delta, base.norm())
}

fn center(a: &Point, b: &Point, c: &Point) -> Option<Point> {
    let ([a, b, c], w) = align([a, b, c]);
    let u = b.minus(&a);
    let v = c.minus(&a);
    let d = 2 * (&u.0 * &v.1 - &u.1 * &v.0);
    let (s, t) = (u.norm(), v.norm());
    let z = Vector(&s * v.1 - &t * u.1, t * u.0 - s * v.0);
    offset(a, w, z, d)
}

pub(crate) fn point(v: &V, d: usize) -> Result<Option<Point>> {
    ensure!(d <= 3, "plane construction too deep");
    let child = |e| point(e, d + 1);
    let out = match op(v)? {
        ("xy", [x, y]) => fractions::eval(x)?
            .zip(fractions::eval(y)?)
            .map(|(x, y)| Point(Vector(x.0 * &y.1, y.0 * &x.1), x.1 * y.1)),
        ("reflect", [x, a, b]) => {
            let (Some(x), Some(a), Some(b)) = (child(x)?, child(a)?, child(b)?) else {
                return Ok(None);
            };
            transfer(true, &a, &b, &x, &a, &b)
        }
        ("circumcenter", [t]) => {
            let [a, b, c] = triangle(t)?;
            let (Some(a), Some(b), Some(c)) = (child(a)?, child(b)?, child(c)?) else {
                return Ok(None);
            };
            center(&a, &b, &c)
        }
        (tag @ ("direct" | "opposite"), [t, p, q]) => {
            let [a, b, c] = triangle(t)?;
            let (Some(a), Some(b), Some(c), Some(p), Some(q)) =
                (child(a)?, child(b)?, child(c)?, child(p)?, child(q)?)
            else {
                return Ok(None);
            };
            transfer(tag == "opposite", &a, &b, &c, &p, &q)
        }
        _ => bail!("invalid plane construction"),
    };
    if let Some(Point(Vector(x, y), w)) = &out {
        ensure!(
            x.bits().max(y.bits()).max(w.bits()) <= 8192,
            "plane coordinates too large"
        );
    }
    Ok(out)
}

fn compare(tag: &str, a: &V, b: &V) -> Result<Option<Fraction>> {
    let [x, y, z] = triangle(a)?;
    let [p, q, r] = triangle(b)?;
    let (Some(x), Some(y), Some(z), Some(p), Some(q), Some(r)) = (
        point(x, 0)?,
        point(y, 0)?,
        point(z, 0)?,
        point(p, 0)?,
        point(q, 0)?,
        point(r, 0)?,
    ) else {
        return Ok(None);
    };
    let ([x, y, z, p, q, r], _) = align([&x, &y, &z, &p, &q, &r]);
    let lengths = |x: Vector, y: Vector, z: Vector| {
        [x.minus(&y).norm(), y.minus(&z).norm(), z.minus(&x).norm()]
    };
    let (a, b) = (lengths(x, y, z), lengths(p, q, r));
    let flag = |test: bool| Some(Fraction(Z::from(u8::from(test)), Z::one()));
    if tag == "congruent" {
        return Ok(flag(a == b));
    }
    // Normalize by the sum of all three squared lengths. A singleton
    // has zero sum and is similar only to another singleton.
    let (s, t) = (a.iter().sum::<Z>(), b.iter().sum::<Z>());
    let similar = s.is_zero() == t.is_zero() && a.iter().zip(b).all(|(u, v)| u * &t == v * &s);
    Ok(if tag == "similar" {
        flag(similar)
    } else if similar {
        Fraction::new(t, s)
    } else {
        None
    })
}

fn observe(q: &V) -> Result<Option<Fraction>> {
    let out = match op(q)? {
        ("abscissa", [p]) => point(p, 0)?.and_then(|Point(Vector(x, _), w)| Fraction::new(x, w)),
        ("ordinate", [p]) => point(p, 0)?.and_then(|Point(Vector(_, y), w)| Fraction::new(y, w)),
        ("distancesquared", [p, q]) => point(p, 0)?.zip(point(q, 0)?).and_then(|(p, q)| {
            let ([x, y], w) = align([&p, &q]);
            Fraction::new(x.minus(&y).norm(), &w * &w)
        }),
        (tag @ ("congruent" | "similar" | "scalesquared"), [a, b]) => compare(tag, a, b)?,
        _ => bail!("invalid plane query"),
    };
    if let Some(x) = &out {
        ensure!(
            x.0.bits() <= 8192 && x.1.bits() <= 8192,
            "plane result too large"
        );
    }
    Ok(out)
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    collect(queries(e)?.iter().map(observe))
}

#[cfg(test)]
mod tests;
