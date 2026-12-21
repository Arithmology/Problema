//! Orthogonal solids. Rust counts occupied cells and exposed faces on a
//! compressed grid. Lean checks signed box volumes and common endpoints.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined volumes, surface areas and containment indicators (1 if true, 0 if false). A box lists the lower corner then the upper corner in xyz order. Lower faces are included and upper faces excluded. Surface counts cavity walls and omits internal seams. Each query requires every coordinate to be defined.";
pub(crate) const OPERATORS: &[&str] = &["solids", "box", "volume", "surface", "contains"];

fn coordinates(xs: &[V], nodes: &mut usize) -> Result<String> {
    Ok(collect(
        xs.iter()
            .map(|x| Ok(format!("{}.eval", fractions::term(x, 1, nodes)?))),
    )?
    .join(" "))
}

// Track the number of signed terms without materializing the expansion.
// Charge products for meets and pairs for squared jumps before replay.
fn shape(e: &V, depth: usize, nodes: &mut usize, boxes: &mut usize) -> Result<(String, usize)> {
    ensure!(depth <= 8, "solid nested too deeply");
    Ok(match op(e)? {
        ("box", xs) if xs.len() == 6 => {
            *boxes += 1;
            ensure!(*boxes <= 8, "at most eight boxes per solid");
            (format!("(Solid.box {})", coordinates(xs, nodes)?), 1)
        }
        (tag @ ("union" | "intersection" | "difference"), [a, b]) => {
            let (left, m) = shape(a, depth + 1, nodes, boxes)?;
            let (right, n) = shape(b, depth + 1, nodes, boxes)?;
            let terms = match tag {
                "union" => m + n + m * n,
                "difference" => m + m * n,
                _ => m * n,
            };
            (format!("(Solid.combine .{tag} {left} {right})"), terms)
        }
        _ => bail!("expected a box or a binary solid operation"),
    })
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("solids", qs) = op(e)? else {
        bail!("expected solid queries")
    };
    ensure!(qs.len() <= 16, "at most sixteen solid queries");
    let (mut nodes, mut work) = (0, 0);
    let mut queries = vec![];
    for q in qs {
        let (tag, [s, args @ ..]) = op(q)? else {
            bail!("missing solid")
        };
        let (body, n) = shape(s, 1, &mut nodes, &mut 0)?;
        work += if tag == "surface" { n * n } else { n };
        ensure!(work <= 128, "signed box expansion too large");
        queries.push(match (tag, args) {
            ("volume" | "surface", []) => format!("(.{tag} {body})"),
            ("contains", [_, _, _]) => format!(
                "(.contains {body} (Solid.point {}))",
                coordinates(args, &mut nodes)?
            ),
            _ => bail!("invalid solid query"),
        });
    }
    Ok(format!("(Solid.solve [{}])", queries.join(", ")))
}

// Reconstruct the reference expression directly from the decoded wording.
pub(crate) fn reading(e: &V) -> Result<String> {
    use reference::fraction;
    fn region(e: &V) -> Result<String> {
        Ok(match op(e)? {
            ("box", [x, y, z, u, v, w]) => format!(
                "(Solid.box {} {} {} {} {} {})",
                fraction(x)?,
                fraction(y)?,
                fraction(z)?,
                fraction(u)?,
                fraction(v)?,
                fraction(w)?
            ),
            ("union", [s, t]) => format!("(Solid.combine .union {} {})", region(s)?, region(t)?),
            ("intersection", [s, t]) => format!(
                "(Solid.combine .intersection {} {})",
                region(s)?,
                region(t)?
            ),
            ("difference", [s, t]) => {
                format!("(Solid.combine .difference {} {})", region(s)?, region(t)?)
            }
            _ => bail!("invalid solid expression"),
        })
    }
    let ("solids", qs) = op(e)? else {
        bail!("missing solid queries")
    };
    let queries = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            ("volume", [s]) => format!("(.volume {})", region(s)?),
            ("surface", [s]) => format!("(.surface {})", region(s)?),
            ("contains", [s, x, y, z]) => format!(
                "(.contains {} (Solid.point {} {} {}))",
                region(s)?,
                fraction(x)?,
                fraction(y)?,
                fraction(z)?
            ),
            _ => bail!("unknown solid query"),
        })
    }))?;
    Ok(format!("(Solid.reading [{}])", queries.join(", ")))
}

pub(crate) enum Shape {
    Block(Box<[Fraction; 6]>),
    Union(Box<Self>, Box<Self>),
    Intersection(Box<Self>, Box<Self>),
    Difference(Box<Self>, Box<Self>),
}

impl Shape {
    pub(crate) fn build(e: &V, cuts: &mut [Vec<Fraction>; 3]) -> Result<Option<Self>> {
        let (tag, args) = op(e)?;
        let result = match (tag, args) {
            ("box", [_, _, _, _, _, _]) => {
                let Some(xs) = args
                    .iter()
                    .map(fractions::eval)
                    .collect::<Result<Option<Vec<_>>>>()?
                else {
                    return Ok(None);
                };
                for (i, x) in xs.iter().enumerate() {
                    cuts[i % 3].push(x.clone());
                }
                Self::Block(
                    xs.into_boxed_slice()
                        .try_into()
                        .map_err(|_| anyhow::anyhow!("invalid box"))?,
                )
            }
            ("union" | "intersection" | "difference", [a, b]) => {
                let (Some(a), Some(b)) = (Self::build(a, cuts)?, Self::build(b, cuts)?) else {
                    return Ok(None);
                };
                let combine = match tag {
                    "union" => Self::Union,
                    "intersection" => Self::Intersection,
                    _ => Self::Difference,
                };
                combine(Box::new(a), Box::new(b))
            }
            _ => bail!("unknown solid"),
        };
        Ok(Some(result))
    }

    pub(crate) fn contains(&self, p: [&Fraction; 3]) -> bool {
        match self {
            Self::Block(b) => (0..3).all(|i| &b[i] <= p[i] && p[i] < &b[i + 3]),
            Self::Union(s, t) => s.contains(p) || t.contains(p),
            Self::Intersection(s, t) => s.contains(p) && t.contains(p),
            Self::Difference(s, t) => s.contains(p) && !t.contains(p),
        }
    }

    // Clear denominators independently on each axis. A run of occupied
    // cells has two end faces. Count its start and double the area.
    fn measure(&self, mut cuts: [Vec<Fraction>; 3], surface: bool) -> Result<Option<Fraction>> {
        for xs in &mut cuts {
            xs.sort();
            xs.dedup();
        }
        let den = cuts
            .each_ref()
            .map(|xs| xs.iter().fold(Z::one(), |d, x| d.lcm(&x.1)));
        let [dx, dy, dz] = std::array::from_fn(|i| {
            let scale = |x: &Fraction| &x.0 * (&den[i] / &x.1);
            cuts[i]
                .windows(2)
                .map(|p| scale(&p[1]) - scale(&p[0]))
                .collect::<Vec<_>>()
        });
        let mut occupied = vec![];
        let mut total = Z::zero();
        for (i, x) in dx.iter().enumerate() {
            for (j, y) in dy.iter().enumerate() {
                for (k, z) in dz.iter().enumerate() {
                    let inside = self.contains([&cuts[0][i], &cuts[1][j], &cuts[2][k]]);
                    let n = occupied.len();
                    occupied.push(inside);
                    if !inside {
                        continue;
                    }
                    if !surface {
                        total += x * y * z;
                        continue;
                    }
                    if i == 0 || !occupied[n - dy.len() * dz.len()] {
                        total += y * z * &den[0]
                    }
                    if j == 0 || !occupied[n - dz.len()] {
                        total += x * z * &den[1]
                    }
                    if k == 0 || !occupied[n - 1] {
                        total += x * y * &den[2]
                    }
                }
            }
        }
        if surface {
            total *= 2;
        }
        let v = Fraction::new(total, den.into_iter().product()).context("invalid solid scale")?;
        ensure!(
            v.0.bits() <= 8192 && v.1.bits() <= 8192,
            "solid measure too large"
        );
        Ok(Some(v))
    }
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("solids", qs) = op(e)? else {
        bail!("expected solid queries")
    };
    collect(qs.iter().map(|q| {
        let (tag, [expr, args @ ..]) = op(q)? else {
            bail!("missing solid")
        };
        let mut cuts = Default::default();
        let Some(s) = Shape::build(expr, &mut cuts)? else {
            return Ok(None);
        };
        match (tag, args) {
            ("volume" | "surface", []) => s.measure(cuts, tag == "surface"),
            ("contains", [x, y, z]) => {
                let (Some(a), Some(b), Some(c)) = (
                    fractions::eval(x)?,
                    fractions::eval(y)?,
                    fractions::eval(z)?,
                ) else {
                    return Ok(None);
                };
                Ok(Some(Fraction(
                    (s.contains([&a, &b, &c]) as u8).into(),
                    Z::one(),
                )))
            }
            _ => bail!("invalid solid query"),
        }
    }))
}

#[cfg(test)]
mod tests;
