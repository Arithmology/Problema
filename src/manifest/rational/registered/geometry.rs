use super::*;

fn side([x, y]: &[String; 2], [a, b]: &[String; 2]) -> String {
    format!("(({x}-{a})^2+({y}-{b})^2)")
}
fn sides(p: &[[String; 2]]) -> [String; 3] {
    std::array::from_fn(|i| side(&p[(i + 1) % 3], &p[(i + 2) % 3]))
}

pub(super) fn coordinate(q: &V) -> Result<Q> {
    use crate::coordinate::{construct, locus, pair};
    let p = &q[1];
    if q[0] == "abscissa" || q[0] == "ordinate" {
        let i = usize::from(q[0] == "ordinate");
        let text = match op(p)? {
            ("xy", _) => return term(&p[i + 1]),
            ("midpoint", [a, b]) => {
                let (Some(a), Some(b)) = (pair(a)?, pair(b)?) else {
                    return Ok(undefined());
                };
                format!("({}/{}+{}/{})/2", lit(&a[i]), a[2], lit(&b[i]), b[2])
            }
            ("intersection", [a, b]) => {
                let (Some(a), Some(b)) = (locus(a)?, locus(b)?) else {
                    return Ok(undefined());
                };
                if &a[0] * &b[1] == &a[1] * &b[0] {
                    return Ok(undefined());
                }
                let cross = |j: usize| {
                    let (u, v) = ((j + 1) % 3, (j + 2) % 3);
                    format!(
                        "({}*{}-{}*{})",
                        lit(&a[u]),
                        lit(&b[v]),
                        lit(&a[v]),
                        lit(&b[u])
                    )
                };
                format!("{}/{}", cross(i), cross(2))
            }
            ("foot", [p, line]) => {
                let (Some(p), Some(l)) = (pair(p)?, locus(line)?) else {
                    return Ok(undefined());
                };
                if l[0].is_zero() && l[1].is_zero() {
                    return if l[2].is_zero() {
                        Ok(expression(format!("{}/{}", lit(&p[i]), p[2])))
                    } else {
                        Ok(undefined())
                    };
                }
                let [a, b, c] = l.each_ref().map(lit);
                let [x, y, w] = p.each_ref().map(lit);
                format!(
                    "({}-{}*({a}*{x}+{b}*{y}+{c}*{w})/({a}^2+{b}^2))/{w}",
                    lit(&p[i]),
                    lit(&l[i])
                )
            }
            _ => bail!("invalid point"),
        };
        return Ok(expression(text));
    }
    let Some(a) = construct(p)? else {
        return Ok(undefined());
    };
    let [x, y, w] = a.each_ref().map(lit);
    if q[0] == "incident" {
        let Some(l) = locus(&q[2])? else {
            return Ok(undefined());
        };
        let [a, b, c] = l.each_ref().map(lit);
        return Ok(expression(zero(&format!("{a}*{x}+{b}*{y}+{c}*{w}"))));
    }
    let Some(b) = construct(&q[2])? else {
        return Ok(undefined());
    };
    let [u, v, t] = b.each_ref().map(lit);
    let num = format!("(({x}*{t}-{u}*{w})^2+({y}*{t}-{v}*{w})^2)");
    let den = format!("({w}*{t})^2");
    Ok(if q[0] == "oncircle" {
        let Some(r) = fractions::eval(&q[3])? else {
            return Ok(undefined());
        };
        expression(zero(&format!("{num}*{}-{}*{den}", r.1, lit(&r.0))))
    } else {
        expression(format!("{num}/{den}"))
    })
}

pub(super) fn plane(q: &V) -> Result<Q> {
    use crate::plane::{Vector, align, point};
    let (tag, args) = op(q)?;
    let p = &args[0];
    let (kind, parts) = op(p)?;
    let points = |t| -> Result<Vec<V>> { Ok(op(t)?.1.to_vec()) };
    let input = match tag {
        "distancesquared" => args.to_vec(),
        "congruent" | "similar" | "scalesquared" => [points(p)?, points(&args[1])?].concat(),
        _ => match kind {
            "xy" => return term(&p[1 + usize::from(tag == "ordinate")]),
            "circumcenter" => points(&parts[0])?,
            "reflect" => vec![
                p[2].clone(),
                p[3].clone(),
                p[1].clone(),
                p[2].clone(),
                p[3].clone(),
            ],
            _ => [points(&p[1])?, parts[1..].to_vec()].concat(),
        },
    };
    let Some(ps) = input
        .iter()
        .map(|p| point(p, 0))
        .collect::<Result<Option<Vec<_>>>>()?
    else {
        return Ok(undefined());
    };
    let w = ps.iter().fold(Z::one(), |s, p| s.lcm(&p.1));
    let coords = ps
        .iter()
        .map(|p| [&p.0.0, &p.0.1].map(|x| lit(&(x * (&w / &p.1)))))
        .collect::<Vec<_>>();
    if tag == "distancesquared" {
        return Ok(expression(format!(
            "{}/{w}^2",
            side(&coords[0], &coords[1])
        )));
    }
    if coords.len() == 6 {
        let a = sides(&coords[..3]);
        let b = sides(&coords[3..]);
        let (s, t) = (format!("({})", a.join("+")), format!("({})", b.join("+")));
        let mut tests = vec![];
        for (u, v) in a.iter().zip(&b) {
            tests.push(if tag == "congruent" {
                zero(&format!("{u}-{v}"))
            } else {
                zero(&format!("{u}*{t}-{v}*{s}"))
            });
        }
        if tag == "similar" {
            tests.push(zero(&format!("{}-{}", zero(&s), zero(&t))))
        }
        if tag == "scalesquared" {
            return Ok(Q(
                t.clone(),
                format!("({s}*{}*{})", nonzero(&t), tests.join("*")),
            ));
        }
        return Ok(expression(tests.join("*")));
    }
    let ([Vector(ax, ay), Vector(bx, by), Vector(cx, cy)], _) = align([&ps[0], &ps[1], &ps[2]]);
    let det = (&bx - &ax) * (&cy - &ay) - (&cx - &ax) * (&by - &ay);
    let [x, y] = &coords[0];
    let diff = |i: usize, j: usize| {
        std::array::from_fn(|k| format!("({}-{})", coords[i][k], coords[j][k]))
    };
    let ([a, b], [c, d]) = (diff(1, 0), diff(2, 0));
    let horizontal = tag == "abscissa";
    let text = if kind == "circumcenter" {
        if det.is_zero() {
            return Ok(undefined());
        }
        let (s, t) = (side(&coords[1], &coords[0]), side(&coords[2], &coords[0]));
        let (origin, num) = if horizontal {
            (x, format!("{s}*{d}-{t}*{b}"))
        } else {
            (y, format!("{t}*{a}-{s}*{c}"))
        };
        format!("({origin}+({num})/(2*({a}*{d}-{b}*{c})))/{w}")
    } else {
        if coords[0] == coords[1] || coords[3] == coords[4] {
            return Ok(undefined());
        }
        let [u, v] = diff(4, 3);
        let re = format!("({c}*{a}+{d}*{b})");
        let im = if kind == "direct" {
            format!("({d}*{a}-{c}*{b})")
        } else {
            format!("({c}*{b}-{d}*{a})")
        };
        let num = if horizontal {
            format!("{u}*{re}-{v}*{im}")
        } else {
            format!("{v}*{re}+{u}*{im}")
        };
        format!(
            "({}+({num})/({a}^2+{b}^2))/{w}",
            coords[3][usize::from(!horizontal)]
        )
    };
    Ok(expression(text))
}

pub(super) fn triangles(args: &[V]) -> Result<Factors> {
    let mut pts = vec![];
    for p in op(&args[0])?.1 {
        let Some(v) = coefficients(p)? else {
            return Ok(Factors::default());
        };
        pts.push(v);
    }
    let w = pts.iter().flatten().fold(Z::one(), |w, f| w.lcm(&f.1));
    let p = pts
        .iter()
        .map(|v| [0, 1].map(|i| lit(&(&v[i].0 * (&w / &v[i].1)))))
        .collect::<Vec<_>>();
    let sides = sides(&p);
    let det = format!(
        "({})",
        sum((0..3)
            .map(|i| format!("{}*({}-{})", p[i][0], p[(i + 1) % 3][1], p[(i + 2) % 3][1]))
            .collect())
    );
    let mut out = Factors::default();
    for q in &args[1..] {
        let (tag, i) = crate::triangles::query(q)?;
        let (a, b, c) = (&sides[i], &sides[(i + 1) % 3], &sides[(i + 2) % 3]);
        let k = format!("({b}+{c}-{a})");
        let (n, d) = match tag {
            "side" | "quadrance" => (a.clone(), format!("{w}^2")),
            "area" => (format!("abs({det})"), format!("(2*{w}^2)")),
            "signedarea" => (det.clone(), format!("(2*{w}^2)")),
            "tangent" => (format!("(2*abs({det}))"), k.clone()),
            "cotangent" => (k.clone(), format!("(2*abs({det}))")),
            "sine" | "spread" => (format!("{det}^2"), format!("({b}*{c})")),
            "cosine" | "cosinesquared" => (format!("{k}^2"), format!("(4*{b}*{c})")),
            "altitude" | "altitudesquared" => (format!("{det}^2"), format!("({a}*{w}^2)")),
            _ => (format!("({a}*{b}*{c})"), format!("(4*{det}^2*{w}^2)")),
        };
        if matches!(
            tag,
            "side" | "sine" | "cosine" | "altitude" | "circumradius"
        ) {
            let sign = if tag == "cosine" {
                format!("{k}*x")
            } else {
                "x".into()
            };
            out.split(
                format!("((x^2*{d}-{n})^2+min(0,{sign})^2+{})", zero(&d)),
                vec![Branch::new(vec![
                    format!("x^2*{d}={n}"),
                    format!("{sign}>=0"),
                    format!("{}=0", zero(&d)),
                ])],
            );
        } else {
            out.split(
                format!("((x*{d}-{n})^2+{})", zero(&d)),
                vec![Branch::new(vec![
                    format!("x*{d}={n}"),
                    format!("{}=0", zero(&d)),
                ])],
            );
        }
    }
    Ok(out)
}

pub(super) fn solid(q: &V) -> Result<Q> {
    use crate::solids::Shape;
    let mut cuts: [Vec<Fraction>; 3] = Default::default();
    let Some(shape) = Shape::build(&q[1], &mut cuts)? else {
        return Ok(undefined());
    };
    if q[0] == "contains" {
        let Some(pt) = op(q)?.1[1..]
            .iter()
            .map(fractions::eval)
            .collect::<Result<Option<Vec<_>>>>()?
        else {
            return Ok(undefined());
        };
        fn test(s: &Shape, pt: &[Fraction]) -> String {
            match s {
                Shape::Block(b) => (0..3)
                    .map(|i| {
                        let cmp = |tag, x: &Fraction| {
                            compare(tag, &lit(&(&x.0 * &pt[i].1)), &lit(&(&pt[i].0 * &x.1)))
                        };
                        format!("({}*{})", cmp("le", &b[i]), cmp("gt", &b[i + 3]))
                    })
                    .collect::<Vec<_>>()
                    .join("*"),
                Shape::Union(a, b) => format!("max({},{})", test(a, pt), test(b, pt)),
                Shape::Intersection(a, b) => format!("({}*{})", test(a, pt), test(b, pt)),
                Shape::Difference(a, b) => format!("({}*(1-{}))", test(a, pt), test(b, pt)),
            }
        }
        return Ok(expression(test(&shape, &pt)));
    }
    for row in &mut cuts {
        row.sort();
        row.dedup();
    }
    let mut terms = vec![];
    for i in 0..cuts[0].len() - 1 {
        for j in 0..cuts[1].len() - 1 {
            for k in 0..cuts[2].len() - 1 {
                let indices = [i, j, k];
                let inside =
                    |is: [usize; 3]| shape.contains(std::array::from_fn(|a| &cuts[a][is[a]]));
                if !inside(indices) {
                    continue;
                }
                let [x, y, z] = std::array::from_fn(|a| {
                    format!(
                        "({}-{})",
                        scalar(&cuts[a][indices[a] + 1]),
                        scalar(&cuts[a][indices[a]])
                    )
                });
                if q[0] == "volume" {
                    terms.push(format!("{x}*{y}*{z}"));
                    continue;
                }
                for (a, (u, v)) in [(&y, &z), (&x, &z), (&x, &y)].iter().enumerate() {
                    let mut prev = indices;
                    if prev[a] == 0 || {
                        prev[a] -= 1;
                        !inside(prev)
                    } {
                        terms.push(format!("2*{u}*{v}"));
                    }
                }
            }
        }
    }
    Ok(expression(sum(terms)))
}
