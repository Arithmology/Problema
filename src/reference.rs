//! Second reading of the decoded statement. Bind tuple patterns instead of
//! compiling projections, and use primitive integer and Boolean operations.
use super::*;

pub(crate) fn atom(v: &V) -> Result<String> {
    if let Some(i) = index(v) {
        return Ok(format!("_p{i}"));
    }
    Ok(match v {
        V::String(s) => quote(s)?,
        V::Bool(b) => format!("Bool.{b}"),
        _ => {
            let n = int(v)?;
            if n.is_negative() {
                format!("(Int.negSucc {})", -n - 1)
            } else {
                format!("(Int.ofNat {n})")
            }
        }
    })
}
pub(crate) fn tuple(xs: &[String]) -> String {
    if xs.len() == 1 {
        xs[0].clone()
    } else {
        format!("({})", xs.join(", "))
    }
}

fn term(v: &V, names: &Map<String, String>) -> Result<String> {
    if !v.is_array() {
        return atom(v);
    }
    let (name, args) = op(v)?;
    if let ("var", [s]) = (name, args) {
        return names.get(string(s)?).cloned().context("unknown coordinate");
    }
    if let ("table", [cols, rows]) = (name, args) {
        let key = tuple(&collect(array(cols)?.iter().map(|x| term(x, names)))?);
        let entries = collect(
            array(rows)?
                .iter()
                .map(|r| Ok(tuple(&collect(array(r)?.iter().map(atom))?))),
        )?;
        return Ok(format!("(decide ({key} ∈ [{}]))", entries.join(", ")));
    }
    let xs = collect(args.iter().map(|x| term(x, names)))?;
    let first = xs.first().context("missing operand")?;
    let fold = |f: &str| {
        xs.iter()
            .skip(1)
            .fold(first.clone(), |a, b| format!("({f} {a} {b})"))
    };
    Ok(match name {
        "distinct" => format!("(decide (List.Nodup [{}]))", xs.join(", ")),
        "abs" => format!("(Int.ofNat (Int.natAbs {first}))"),
        "not" => format!("(Bool.not {first})"),
        "if" => format!("(if {first} = true then {} else {})", xs[1], xs[2]),
        "implies" => format!("(Bool.or (Bool.not {first}) {})", xs[1]),
        "and" => fold("Bool.and"),
        "or" => fold("Bool.or"),
        "mul" => fold("Int.mul"),
        "add" => fold("Int.add"),
        "sub" => fold("Int.sub"),
        "mod" => fold("Int.emod"),
        "min" | "max" => {
            let (left, right) = if name == "min" {
                ("_a", "_b")
            } else {
                ("_b", "_a")
            };
            format!(
                "(let _a := {first}; let _b := {}; if _a ≤ _b then {left} else {right})",
                xs[1]
            )
        }
        _ => {
            let (a, b) = if matches!(name, "gt" | "ge") {
                (&xs[1], first)
            } else {
                (first, &xs[1])
            };
            let rel = match name {
                "eq" => "=",
                "ne" => "≠",
                "le" | "ge" => "≤",
                "lt" | "gt" => "<",
                _ => bail!("unknown comparison"),
            };
            format!("(decide ({a} {rel} {b}))")
        }
    })
}
fn rule(e: &V, x: &str) -> Result<String> {
    Ok(match op(e)? {
        ("free", []) => "True".into(),
        ("square", [n]) => format!("(Int.mul {x} {x} = {})", atom(n)?),
        ("power", [m, n]) => {
            let (m, n) = (atom(m)?, atom(n)?);
            let base = format!("({x} ^ (Int.natAbs {m}))");
            format!("(if {m} < 0 then Int.mul {base} {n} = 1 else {base} = {n})")
        }
        ("quadratic", [a, b, c]) => format!(
            "(Int.add (Int.add (Int.mul (Int.mul {} {x}) {x}) (Int.mul {} {x})) {} = 0)",
            atom(a)?,
            atom(b)?,
            atom(c)?
        ),
        ("le", [a, b]) => format!("(Int.mul {} {x} ≤ {})", atom(a)?, atom(b)?),
        ("and", [a, b]) => format!("({} ∧ {})", rule(a, x)?, rule(b, x)?),
        ("or", [a, b]) => format!("({} ∨ {})", rule(a, x)?, rule(b, x)?),
        ("except", [a, b]) => format!("({} ∧ ¬ {})", rule(a, x)?, rule(b, x)?),
        ("not", [a]) => format!("(¬ {})", rule(a, x)?),
        ("move", [k, a]) => rule(a, &format!("(Int.sub {x} {})", atom(k)?))?,
        ("reflect", [a]) => rule(a, &format!("(Int.neg {x})"))?,
        _ => bail!("invalid single-variable meaning"),
    })
}
// Interpret the decoded arithmetic directly as partial operations on Rat.
// No calls to the candidate evaluator or the Term compiler.
pub(crate) fn fraction(v: &V) -> Result<String> {
    if !v.is_array() {
        return Ok(format!("(some (Rat.ofInt {}))", atom(v)?));
    }
    let (name, args) = op(v)?;
    if let ("when", [t, value]) = (name, args) {
        let (cmp, [a, b]) = op(t)? else {
            bail!("invalid comparison")
        };
        let test = match cmp {
            "eq" => "x = y",
            "ne" => "x ≠ y",
            "le" => "x ≤ y",
            "lt" => "x < y",
            "ge" => "y ≤ x",
            "gt" => "y < x",
            _ => bail!("invalid comparison"),
        };
        return Ok(format!(
            "({}.bind (fun x => {}.bind (fun y => if decide ({test}) then {} else none)))",
            fraction(a)?,
            fraction(b)?,
            fraction(value)?
        ));
    }
    let a = fraction(&v[1])?;
    if name == "abs" {
        return Ok(format!("({a}.map Rat.abs)"));
    }
    if name == "neg" {
        return Ok(format!("({a}.map Neg.neg)"));
    }
    let b = fraction(&v[2])?;
    let op = match name {
        "add" => "x + y",
        "sub" => "x - y",
        "mul" => "x * y",
        "min" => "min x y",
        "max" => "max x y",
        "div" => {
            return Ok(format!(
                "({a}.bind (fun x => {b}.bind (fun y => if y = 0 then none else some (x / y))))"
            ));
        }
        _ => bail!("invalid rational operator"),
    };
    Ok(format!("({a}.bind (fun x => {b}.map (fun y => {op})))"))
}

// Interpret the displayed events pointwise, independently of both the
// candidate masks and the compiler. Independence uses normalized probabilities.
fn probabilities(v: &V) -> Result<String> {
    fn at(e: &V) -> Result<String> {
        Ok(match op(e)? {
            ("event", ids) => {
                let xs = collect(ids.iter().map(|x| Ok(int(x)?.to_string())))?;
                format!("decide (_i ∈ [{}])", xs.join(", "))
            }
            ("full", []) => "true".into(),
            ("complement", [a]) => format!("(!({}))", at(a)?),
            ("union", [a, b]) => format!("({} || {})", at(a)?, at(b)?),
            ("intersection", [a, b]) => format!("({} && {})", at(a)?, at(b)?),
            ("difference", [a, b]) => format!("({} && !({}))", at(a)?, at(b)?),
            _ => bail!("invalid event"),
        })
    }
    let [space, queries @ ..] = op(v)?.1 else {
        bail!("missing space")
    };
    let weights = collect(op(space)?.1.iter().map(fraction))?.join(", ");
    let mut readings = Vec::new();
    for q in queries {
        let term = match op(q)? {
            ("chance", [a]) => format!(".chance (fun _i => {}) (fun _ => true)", at(a)?),
            ("chance", [a, g]) => format!(".chance (fun _i => {}) (fun _i => {})", at(a)?, at(g)?),
            ("independent", [a, b]) => format!(
                ".independent (fun _i => {}) (fun _i => {}) (fun _ => true)",
                at(a)?,
                at(b)?
            ),
            ("independent", [a, b, g]) => format!(
                ".independent (fun _i => {}) (fun _i => {}) (fun _i => {})",
                at(a)?,
                at(b)?,
                at(g)?
            ),
            _ => bail!("invalid probability query"),
        };
        readings.push(term);
    }
    Ok(format!(
        "(Probability.reading [{weights}] [{}])",
        readings.join(", ")
    ))
}

/// The stated field, printed from the question. Only the irreducibility
/// evidence, a proof hint for the kernel, comes from the candidate's search.
/// A ring bundle read directly from the JSON: integers enter extensions by
/// the ring's own integer map.
pub(crate) fn ring(v: &V) -> Result<String> {
    let casts = |cs: &[V]| -> Result<String> {
        let xs = collect(cs.iter().map(|c| {
            Ok(format!(
                "Lean.Grind.Ring.intCast.intCast ({} : Int)",
                int(c)?
            ))
        }))?;
        Ok(xs.join(", "))
    };
    Ok(match op(v)? {
        ("integers", []) => "Number.integers".into(),
        ("residues", [n]) => format!("(Number.residues {})", int(n)?),
        ("rationals", []) => "(Number.Field.infinite Number.rationals)".into(),
        ("modulo", [p]) => format!(
            "(Number.prime {} (Prime.of_test (by decide +kernel)))",
            int(p)?
        ),
        ("adjoin", [base, cs @ ..]) => match op(base)? {
            ("rationals", []) => format!("(Number.Field.infinite {})", field(v)?),
            ("modulo", [p]) => {
                exact::field(v)?;
                format!(
                    "(Number.galois {} (Prime.of_test (by decide +kernel)) [{}] ((Extension.finite_iff (all := List.finRange {}) List.mem_finRange _).mp (by decide +kernel)))",
                    int(p)?,
                    casts(cs)?,
                    int(p)?
                )
            }
            _ => bail!("adjoin to the rationals or a prime field"),
        },
        ("extend", [base, cs @ ..]) => format!("(Number.extend {} [{}])", ring(base)?, casts(cs)?),
        _ => bail!("expected integers, residues, rationals, modulo, adjoin or extend"),
    })
}

pub(crate) fn field(v: &V) -> Result<String> {
    let prime = |p: &V| -> Result<String> {
        Ok(format!(
            "(Number.modulo {} (Prime.of_test (by decide +kernel)))",
            int(p)?
        ))
    };
    Ok(match op(v)? {
        ("rationals", []) => "Number.rationals".into(),
        ("modulo", [p]) => prime(p)?,
        ("adjoin", [base, cs @ ..]) => {
            let found = exact::field(v)?;
            let ints = collect(cs.iter().map(|c| Ok(format!("({} : Int)", int(c)?))))?;
            match op(base)? {
                ("rationals", []) => format!(
                    "(Number.adjoin Number.rationals [{}] (Extension.certify_sound [{}] {} (by decide +kernel)))",
                    ints.iter()
                        .map(|c| format!("({c} : Rat)"))
                        .collect::<Vec<_>>()
                        .join(", "),
                    ints.join(", "),
                    exact::evidence(&found.evidence)
                ),
                ("modulo", [p]) => format!(
                    "(Number.adjoin {} [{}] ((Extension.finite_iff (all := List.finRange {}) List.mem_finRange _).mp (by decide +kernel)))",
                    prime(p)?,
                    ints.iter()
                        .map(|c| format!("Lean.Grind.Ring.intCast.intCast {c}"))
                        .collect::<Vec<_>>()
                        .join(", "),
                    int(p)?
                ),
                _ => bail!("adjoin to the rationals or a prime field"),
            }
        }
        _ => bail!("expected rationals, modulo or adjoin"),
    })
}

pub(crate) fn column(v: &V, name: &str) -> Result<String> {
    let (tag, xs) = op(v)?;
    ensure!(tag == name, "unexpected column");
    Ok(format!(
        "[{}]",
        collect(xs.iter().map(fraction))?.join(", ")
    ))
}
// Preserve the displayed order and partiality of every outcome. The
// specification computes expectations of centered products directly.
fn moments(e: &V) -> Result<String> {
    let [space, queries @ ..] = op(e)?.1 else {
        bail!("missing space")
    };
    let weights = column(space, "weights")?;
    let mut readings = Vec::new();
    for q in queries {
        let values = |v| column(v, "values");
        readings.push(match op(q)? {
            ("expectation", [x]) => format!(".expectation {}", values(x)?),
            ("variance", [x]) => format!(".variance {}", values(x)?),
            ("covariance", [x, y]) => format!(".covariance {} {}", values(x)?, values(y)?),
            _ => bail!("invalid moment query"),
        });
    }
    Ok(format!(
        "(Moment.reading {weights} [{}])",
        readings.join(", ")
    ))
}

// The direct reading inspects the actual residuals of the fitted lines.
fn regression(e: &V) -> Result<String> {
    let [space, x, y, queries @ ..] = op(e)?.1 else {
        bail!("missing regression data")
    };
    if let ("predictors", cols) = op(x)? {
        return design(space, cols, y, queries);
    }
    let mut readings = Vec::new();
    for q in queries {
        readings.push(match op(q)? {
            ("slope", []) => ".slope".into(),
            ("intercept", []) => ".intercept".into(),
            ("predict", [t]) => format!(".predict {}", fraction(t)?),
            ("residual", [t, v]) => format!(".residual {} {}", fraction(t)?, fraction(v)?),
            ("mse", []) => ".mse".into(),
            ("rss", []) => ".rss".into(),
            ("rsquared", []) => ".rsquared".into(),
            _ => bail!("invalid regression query"),
        });
    }
    Ok(format!(
        "(Regression.reading {} {} {} [{}])",
        column(space, "weights")?,
        column(x, "values")?,
        column(y, "values")?,
        readings.join(", ")
    ))
}

// With several predictors the specification takes the value that every
// minimizing coefficient vector shares. Coefficient 0 is the intercept.
fn design(space: &V, cols: &[V], y: &V, queries: &[V]) -> Result<String> {
    let point = |ts: &[V]| -> Result<String> {
        Ok(format!(
            "[{}]",
            collect(ts.iter().map(fraction))?.join(", ")
        ))
    };
    let mut readings = Vec::new();
    for q in queries {
        readings.push(match op(q)? {
            ("intercept", []) => ".coefficient 0".into(),
            ("coefficient", [j]) => {
                format!(".coefficient {}", j.as_u64().context("invalid position")?)
            }
            ("predict", ts) => format!(".predict {}", point(ts)?),
            ("residual", [ts @ .., v]) => format!(".residual {} {}", point(ts)?, fraction(v)?),
            ("mse", []) => ".mse".into(),
            ("rss", []) => ".rss".into(),
            ("rsquared", []) => ".rsquared".into(),
            _ => bail!("invalid regression query"),
        });
    }
    let columns = collect(cols.iter().map(|c| column(c, "values")))?;
    Ok(format!(
        "(LeastSquares.reading {} [{}] {} [{}])",
        column(space, "weights")?,
        columns.join(", "),
        column(y, "values")?,
        readings.join(", ")
    ))
}

// The independent reading expands ordered samples and tests each
// statistic on the resulting list, before any repeated value is merged.
pub(crate) fn estimation(e: &V) -> Result<String> {
    fn sample(v: &V) -> Result<String> {
        let (tag, args) = op(v)?;
        Ok(match (tag, args) {
            ("sample", [w, x]) => format!(
                "(Estimation.Design.sample {} {})",
                column(w, "weights")?,
                column(x, "values")?
            ),
            ("point", [t]) => format!("(Estimation.Design.sample [some 1] [{}])", fraction(t)?),
            ("add" | "sub" | "mul" | "min" | "max", [a, b]) => {
                let f = match tag {
                    "add" => "x+y",
                    "sub" => "x-y",
                    "mul" => "x*y",
                    "min" => "min x y",
                    _ => "max x y",
                };
                format!(
                    "(Estimation.Design.join (fun x y => {f}) {} {})",
                    sample(a)?,
                    sample(b)?
                )
            }
            ("minimum" | "maximum", [n, a]) => {
                let k = n.as_u64().context("missing sample size")?;
                let least = tag == "minimum";
                format!("(Estimation.Design.extreme {least} {k} {})", sample(a)?)
            }
            ("average" | "sum" | "product", [n, a]) => {
                let k = n.as_u64().context("missing sample size")?;
                let f = match tag {
                    "product" => "x*y",
                    _ => "x+y",
                };
                let draws = format!(
                    "(Estimation.Design.draws (fun x y => {f}) {k} {})",
                    sample(a)?
                );
                if tag == "average" {
                    format!("(Estimation.Design.map (fun x => x / (({k} : Nat) : Rat)) {draws})")
                } else {
                    draws
                }
            }
            _ => bail!("invalid sampling design"),
        })
    }
    let [d, qs @ ..] = op(e)?.1 else {
        bail!("missing sampling design")
    };
    let mut readings = Vec::new();
    for q in qs {
        readings.push(match op(q)? {
            ("support", []) => ".support".into(),
            ("expectation", []) => ".expectation".into(),
            ("variance", []) => ".variance".into(),
            ("mass", [t]) => format!(".mass {}", fraction(t)?),
            ("cdf", [t]) => format!(".cdf {}", fraction(t)?),
            ("bias", [t]) => format!(".bias {}", fraction(t)?),
            ("mse", [t]) => format!(".mse {}", fraction(t)?),
            ("mae", [t]) => format!(".mae {}", fraction(t)?),
            _ => bail!("invalid estimation query"),
        });
    }
    Ok(format!(
        "(Estimation.reading {} [{}])",
        sample(d)?,
        readings.join(", ")
    ))
}

fn rationals(p: &V) -> Result<String> {
    let values = if let Some(f) = fragments::find(&p["where"]) {
        (f.reading)(&p["where"])?
    } else if p["where"][0] == "probabilities" {
        probabilities(&p["where"])?
    } else if p["where"][0] == "moments" {
        moments(&p["where"])?
    } else if p["where"][0] == "regression" {
        regression(&p["where"])?
    } else {
        let xs = collect(op(&p["where"])?.1.iter().map(fraction))?.join(", ");
        format!("([{xs}] : List (Option Rat))")
    };
    let question = match string(&p["ask"])? {
        q @ ("min" | "max") => format!("(.{q} (Fraction.rank (Fraction.domain {values}).values))"),
        "prove-le" => format!(
            "(.prove (fun x => {}.any (fun y => decide (x ≤ y)) = true))",
            fraction(&p["bound"])?
        ),
        q @ ("one" | "unique" | "all" | "count" | "classify") => format!(".{q}"),
        _ => bail!("invalid rational question"),
    };
    // Reference specifications may use existence and choice. Only the compiled
    // evaluator must be executable.
    let prefix = if fragments::find(&p["where"]).is_some() || regression::several(&p["where"]) {
        "noncomputable "
    } else {
        ""
    };
    Ok(format!(
        "{prefix}def reference := Meaning.mk (X := Rat) none (fun x => some x ∈ {values}) {question}\n"
    ))
}
// Read the displayed slope, offset and divisor directly from the decoded
// equation. The rule tests the original quotient, including its pole.
fn proportion(p: &V) -> Result<String> {
    fn affine(v: &V) -> Result<(String, String)> {
        let x = j!(["var", "x"]);
        let (term, k) = if let Ok(("add", [t, k])) = op(v) {
            (t, Some(k))
        } else {
            (v, None)
        };
        let slope = if term == &x {
            Some(j!(1))
        } else if let Ok(("mul", [a, y])) = op(term)
            && y == &x
        {
            Some(a.clone())
        } else {
            None
        };
        if let Some(a) = slope {
            Ok((fraction(&a)?, fraction(k.unwrap_or(&j!(0)))?))
        } else {
            Ok((fraction(&j!(0))?, fraction(v)?))
        }
    }
    fn read(e: &V) -> Result<(String, String)> {
        match op(e)? {
            (name @ ("and" | "or"), [p, q]) => {
                let (l, f) = read(p)?;
                let (r, g) = read(q)?;
                let (op, ctor) = if name == "and" {
                    ("&&", "both")
                } else {
                    ("||", "either")
                };
                Ok((
                    format!("({l} {op} {r})"),
                    format!("(Ratio.Formula.{ctor} {f} {g})"),
                ))
            }
            ("eq", [lhs, r]) => {
                let ("div", [num, den]) = op(lhs)? else {
                    bail!("missing quotient")
                };
                let (a, b) = affine(num)?;
                let (c, d) = affine(den)?;
                let rate = fraction(r)?;
                let rule = format!(
                    "({a}.any fun a => {b}.any fun b => {c}.any fun c => {d}.any fun d => {rate}.any fun r => decide (c*x+d ≠ 0 ∧ (a*x+b)/(c*x+d) = r))"
                );
                Ok((
                    rule,
                    format!("(Ratio.Formula.ratio {a} {b} {c} {d} {rate})"),
                ))
            }
            _ => bail!("invalid proportion"),
        }
    }
    let (test, e) = read(&p["where"][1])?;
    let q = match string(&p["ask"])? {
        q @ ("min" | "max") => format!("(.{q} {e}.space.cost)"),
        "prove-le" => format!(
            "(.prove (fun x => {}.any (fun y => decide (x ≤ y)) = true))",
            fraction(&p["bound"])?
        ),
        "classify" => ".classifySize".into(),
        q @ ("one" | "unique" | "all" | "count") => format!(".{q}"),
        _ => bail!("invalid ratio question"),
    };
    Ok(format!(
        "def reference := Meaning.mk (X := Rat) none (fun x => {test} = true) {q}\n"
    ))
}

// Several unknowns. Read each quantity as a sum of signed, scaled
// variables and constants, coordinate by coordinate in name order.
fn proportions(p: &V) -> Result<String> {
    let ("ratios", [tree, observed]) = op(&p["where"])? else {
        bail!("missing proportion")
    };
    let ("observe", [quantity]) = op(observed)? else {
        bail!("missing observed quantity")
    };
    fn names(v: &V, out: &mut Set<String>) {
        if let Some(xs) = v.as_array() {
            match xs.as_slice() {
                [tag, name] if tag == "var" => {
                    out.extend(name.as_str().map(str::to_owned));
                }
                [_, args @ ..] => args.iter().for_each(|a| names(a, out)),
                [] => (),
            }
        }
    }
    let mut unknowns = Set::new();
    names(tree, &mut unknowns);
    names(quantity, &mut unknowns);
    let unknowns: Vec<String> = unknowns.into_iter().collect();
    // Coordinate i is unknown i, the last coordinate the constant.
    fn linear(v: &V, unknowns: &[String]) -> Result<Vec<Option<V>>> {
        let width = unknowns.len() + 1;
        let mut terms = vec![None; width];
        let mut found = Set::new();
        names(v, &mut found);
        if found.is_empty() {
            terms[width - 1] = Some(v.clone());
            return Ok(terms);
        }
        let each = |xs: Vec<Option<V>>, f: &dyn Fn(V) -> V| -> Vec<Option<V>> {
            xs.into_iter().map(|t| t.map(f)).collect()
        };
        let known = |c: &V| {
            let mut s = Set::new();
            names(c, &mut s);
            s.is_empty()
        };
        let (name, args) = op(v)?;
        match (name, args) {
            ("var", [u]) => {
                let at = unknowns.iter().position(|x| Some(x.as_str()) == u.as_str());
                terms[at.context("unknown variable")?] = Some(j!(1));
            }
            ("add", [a, rest @ ..]) if !rest.is_empty() => {
                terms = linear(a, unknowns)?;
                for b in rest {
                    for (t, u) in terms.iter_mut().zip(linear(b, unknowns)?) {
                        *t = match (t.take(), u) {
                            (Some(t), Some(u)) => Some(j!(["add", t, u])),
                            (t, u) => t.or(u),
                        };
                    }
                }
            }
            ("sub", [a, b]) => {
                terms = linear(a, unknowns)?;
                for (t, u) in terms.iter_mut().zip(linear(b, unknowns)?) {
                    *t = match (t.take(), u) {
                        (Some(t), Some(u)) => Some(j!(["sub", t, u])),
                        (None, Some(u)) => Some(j!(["neg", u])),
                        (t, None) => t,
                    };
                }
            }
            ("neg", [a]) => terms = each(linear(a, unknowns)?, &|t| j!(["neg", t])),
            ("mul", [c, a]) if known(c) => {
                terms = each(linear(a, unknowns)?, &|t| j!(["mul", c, t]));
            }
            ("mul", [a, c]) if known(c) => {
                terms = each(linear(a, unknowns)?, &|t| j!(["mul", t, c]));
            }
            ("div", [a, c]) if known(c) => {
                terms = each(linear(a, unknowns)?, &|t| j!(["div", t, c]));
            }
            _ => bail!("not affine in the unknowns"),
        }
        Ok(terms)
    }
    let quantity_of = |v: &V| -> Result<String> {
        let terms = linear(v, &unknowns)?;
        let mut shown = collect(terms.iter().map(|t| fraction(t.as_ref().unwrap_or(&j!(0)))))?;
        let constant = shown.pop().context("missing constant")?;
        Ok(format!(
            "(Proportion.Affine.mk [{}] {constant})",
            shown.join(", ")
        ))
    };
    fn read(e: &V, quantity_of: &dyn Fn(&V) -> Result<String>) -> Result<String> {
        match op(e)? {
            (name @ ("and" | "or"), [p, q]) => {
                let ctor = if name == "and" { "both" } else { "either" };
                Ok(format!(
                    "(Proportion.Formula.{ctor} {} {})",
                    read(p, quantity_of)?,
                    read(q, quantity_of)?
                ))
            }
            ("eq", [lhs, r]) => {
                let ("div", [num, den]) = op(lhs)? else {
                    bail!("missing quotient")
                };
                Ok(format!(
                    "(Proportion.Formula.ratio {} {} {})",
                    quantity_of(num)?,
                    quantity_of(den)?,
                    fraction(r)?
                ))
            }
            _ => bail!("invalid proportion"),
        }
    }
    let problem = format!(
        "(Proportion.Problem.mk {} {} {})",
        unknowns.len(),
        read(tree, &quantity_of)?,
        quantity_of(quantity)?
    );
    let q = match string(&p["ask"])? {
        q @ ("min" | "max") => format!("(.{q} {problem}.space.cost)"),
        "prove-le" => format!(
            "(.prove (fun x => {}.any (fun y => decide (x ≤ y)) = true))",
            fraction(&p["bound"])?
        ),
        "classify" => ".classifySize".into(),
        q @ ("one" | "unique" | "all" | "count") => format!(".{q}"),
        _ => bail!("invalid ratio question"),
    };
    Ok(format!(
        "def reference := Meaning.mk (X := Rat) none (fun x => {problem}.holds x) {q}\n"
    ))
}

pub(crate) fn meaning(p: &V) -> Result<String> {
    if ratios::several(&p["where"]) {
        return proportions(p);
    }
    if p["where"][0] == "ratios" {
        return proportion(p);
    }
    if fractions::finite(&p["where"]) {
        return rationals(p);
    }
    if has(p, "sets") {
        return logic::sets::meaning(p);
    }
    if has(p, "booleans") {
        return propositional(p);
    }
    let q = string(&p["ask"])?;
    if !has(p, "domains") && !has(p, "integers") {
        let ask = match q {
            "prove-le" => format!("(.prove (fun x => {} ≥ x))", atom(&p["bound"])?),
            "min" | "max" => format!("(.{q} (fun x => x))"),
            "classify" => ".classifyInt".into(),
            _ => format!(".{q}"),
        };
        return Ok(format!(
            "def reference := Meaning.mk (X := Int) none (fun _x => {}) {ask}\n",
            rule(&p["where"], "_x")?
        ));
    }
    let system = has(p, "integers");
    let mut keys = if system {
        collect(array(&p["integers"])?.iter().map(string))?
    } else {
        obj(&p["domains"])?.keys().map(String::as_str).collect()
    };
    keys.sort();
    let mut names = Map::new();
    let mut types = vec![];
    let mut domains = vec![];
    for (i, key) in keys.into_iter().enumerate() {
        let v = format!("_v{i}");
        names.insert(key.to_owned(), v.clone());
        let d = &p["domains"][key];
        let ty = if system {
            "Int"
        } else if let V::Array(xs) = d {
            domains.push(format!(
                "({v} ∈ [{}])",
                collect(xs.iter().map(atom))?.join(", ")
            ));
            match xs.first() {
                Some(V::String(_)) => "String",
                Some(V::Bool(_)) => "Bool",
                _ => "Int",
            }
        } else {
            domains.push(format!(
                "({v} ≥ {} ∧ {v} ≤ {})",
                atom(&d["range"][0])?,
                atom(&d["range"][1])?
            ));
            "Int"
        };
        types.push(ty);
    }
    let row = if types.is_empty() {
        "Unit".into()
    } else {
        types.join(" × ")
    };
    let bind = if names.is_empty() {
        "fun _r => ".into()
    } else {
        format!(
            "fun _r => let {} := _r; ",
            tuple(&names.values().cloned().collect::<Vec<_>>())
        )
    };
    let scope = if system {
        "none".into()
    } else {
        let d = if domains.is_empty() {
            "_r ∈ [()]".into()
        } else {
            domains.join(" ∧ ")
        };
        format!("(some ({bind}{d}))")
    };
    let rule = term(&p["where"], &names)?;
    let ask = match q {
        "min" | "max" => format!("(.{q} ({bind}{}))", term(&p["cost"], &names)?),
        "prove" => format!("(.prove ({bind}{} = true))", term(&p["claim"], &names)?),
        "classify" if system => ".classifySize".into(),
        _ => format!(".{q}"),
    };
    Ok(format!(
        "def reference := Meaning.mk (X := {row}) {scope} ({bind}{rule} = true) {ask}\n"
    ))
}

// Read the parsed formula directly as Boolean conditions, without the
// primary compiler's gates, reduction rules or node identifiers.
pub(crate) fn proposition(expr: &V, names: &[V]) -> Result<String> {
    if expr.is_boolean() {
        return Ok(expr.to_string());
    }
    let (name, args) = op(expr)?;
    if let ("var", [v]) = (name, args) {
        let pos = names.iter().position(|k| k == v).context("unknown bit")?;
        return Ok(format!("(_env {})", names.len() - 1 - pos));
    }
    if let ("le" | "lt" | "ge" | "gt", [a, b]) = (name, args) {
        let relation = match name {
            "le" => "≤",
            "lt" => "<",
            "ge" => "≥",
            _ => ">",
        };
        return Ok(format!("(decide ({} {relation} {}))", atom(a)?, atom(b)?));
    }
    let parts = collect(args.iter().map(|x| proposition(x, names)))?;
    connect(name, parts)
}
pub(crate) fn connect(name: &str, parts: Vec<String>) -> Result<String> {
    Ok(match (name, parts.as_slice()) {
        ("and" | "or", [_, _, ..]) => parts
            .into_iter()
            .rev()
            .reduce(|right, left| {
                if name == "and" {
                    format!("(bif {left} then {right} else false)")
                } else {
                    format!("(bif {left} then true else {right})")
                }
            })
            .unwrap(),
        ("not", [x]) => format!("(bif {x} then false else true)"),
        ("implies", [a, b]) => format!("(bif {a} then {b} else true)"),
        ("if", [a, b, c]) => format!("(bif {a} then {b} else {c})"),
        ("eq" | "iff", [a, b]) => {
            format!("(let t := {b}; bif {a} then t else (bif t then false else true))")
        }
        ("ne" | "xor", [a, b]) => {
            format!("(let t := {b}; bif {a} then (bif t then false else true) else t)")
        }
        _ => bail!("unknown Boolean connective"),
    })
}
fn propositional(p: &V) -> Result<String> {
    let names = array(&p["booleans"])?;
    let n = names.len();
    let predicate = |key: &str| -> Result<String> {
        Ok(format!(
            "(fun _row => let _env := Logic.fill {n} _row Logic.blank; {} = true)",
            proposition(&p[key], names)?
        ))
    };
    let q = string(&p["ask"])?;
    let role = match q {
        "min" | "max" => {
            let mut cost = "(0 : Int)".to_owned();
            for (i, w) in array(&p["cost"])?[1..].iter().enumerate().rev() {
                cost = format!(
                    "((bif _row{}.1 then {} else (0 : Int)) + {cost})",
                    ".2".repeat(i),
                    atom(w)?
                );
            }
            format!("(.{q} (fun _row => {cost}))")
        }
        "prove" => format!("(.prove {})", predicate("claim")?),
        "classify" => ".classifySize".into(),
        _ => format!(".{q}"),
    };
    Ok(format!(
        "def reference := Meaning.mk (X := Logic.Bits {n}) none {} {role}\n",
        predicate("where")?
    ))
}

/// The topics of the Lean dictionary, `Problema.dictionary` in
/// `Problema/Meaning.lean`, in the same order. Lean reads both texts of a
/// question with a listed topic itself, and its certificate carries `stated`.
/// A family that is missing here, such as `fieldsolve` until it has a decoder,
/// is certified as before and its status says that only Rust read its texts.
/// To add one, write its decoder in a `Problema/Reading*.lean` file, give it a
/// `Topic` in `Problema/Meaning.lean`, list it in `dictionary` and
/// `Topic.words`, and list its rule word here.
pub(crate) const TOPICS: &[&str] = &[
    "integer",
    "ratio",
    "domains",
    "integers",
    "booleans",
    "sets",
    "values",
    "linsolve",
    "subspaces",
    "spectrum",
    "factors",
    "polyroots",
    "matrices",
    "polynomial",
    "equations",
    "polysys",
    "radicals",
    "finitegroups",
    "rings",
    "extensions",
    "symmetry",
    "trigpoly",
    "divisors",
    "nonlinear",
    "summation",
    "recurrence",
    "generating",
    "counting",
    "approach",
    "continuity",
    "derivatives",
    "integrals",
    "convergence",
    "ode",
    "pde",
    "evolution",
    "signs",
    "piecewise",
    "regions",
    "projections",
    "compactness",
    "topology",
    "components",
    "homeomorphism",
    "measure",
    "coordinate",
    "plane",
    "triangles",
    "rotations",
    "solids",
    "probabilities",
    "moments",
    "regression",
    "estimation",
    "inference",
    "distribution",
    "quantified",
    "induction",
    "conjectures",
];

/// The topic of the Lean dictionary that reads a question, found as
/// `Statement.topic` finds it, or `None` if Lean has no reading for it.
pub(crate) fn topic(p: &V) -> Option<&'static str> {
    let named = ["domains", "integers", "booleans", "sets"]
        .into_iter()
        .find(|k| has(p, k));
    let word = match named {
        Some(k) => k,
        None => match p["where"][0].as_str() {
            Some("ratios") => "ratio",
            Some(w) if fractions::finite(&p["where"]) => w,
            _ => "integer",
        },
    };
    TOPICS.iter().copied().find(|t| *t == word)
}

/// A Lean string literal with exactly the characters of `s`.
pub(crate) fn literal(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' | '\\' => {
                out.push('\\');
                out.push(c);
            }
            '\n' => out.push_str("\\n"),
            c if c.is_ascii_control() => out.push_str(&format!("\\x{:02x}", c as u32)),
            c if c.is_control() => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
