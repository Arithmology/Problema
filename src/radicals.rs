//! A single quadratic generator. Rust clears the radicand's denominator
//! and works in an integer basis. Lean reduces over the original rationals.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined rational results for one nonnegative radicand d. Use surd(a,b) for a + bT with T squared equal to d. Conjugation negates T. Constant and coefficient refer to the formal basis 1,T even for square d. Trace is the sum with the conjugate, norm the product. For sign, compare and value take the nonnegative root. Compare gives the sign of the first minus the second. Value requires a rational result. Undefined inputs propagate.";
pub(crate) const OPERATORS: &[&str] = &[
    "radicals",
    "surd",
    "conjugate",
    "power",
    "sign",
    "compare",
    "value",
    "constant",
    "coefficient",
    "trace",
    "norm",
];

fn exponent(n: &V) -> Result<usize> {
    n.as_u64()
        .filter(|&k| k <= 64)
        .map(|k| k as usize)
        .context("expected a fixed radical exponent from 0 to 64")
}

// Charge every scalar node, including a copy of the radicand at each
// surd, as often as it would occur with all powers expanded.
struct Budget {
    radicand: usize,
    expanded: usize,
}

impl Budget {
    fn compile(&mut self, e: &V, depth: usize, copies: usize) -> Result<String> {
        ensure!(depth <= 10 && copies <= 128, "radical expression too large");
        let body = match op(e)? {
            ("surd", [a, b]) => {
                let mut size = self.radicand;
                let x = fractions::term(a, 1, &mut size)?;
                let y = fractions::term(b, 1, &mut size)?;
                self.expanded += size * copies;
                ensure!(self.expanded <= 384, "radical expansion too large");
                format!("surd {x}.eval {y}.eval")
            }
            (name @ ("add" | "sub" | "mul"), [x, y]) => format!(
                "{name} {} {}",
                self.compile(x, depth + 1, copies)?,
                self.compile(y, depth + 1, copies)?,
            ),
            ("conjugate", [x]) => format!("conjugate {}", self.compile(x, depth + 1, copies)?),
            ("power", [x, n]) => {
                let k = exponent(n)?;
                format!(
                    "power {} {k}",
                    self.compile(x, depth + 1, copies * k.max(1))?
                )
            }
            _ => bail!("invalid radical expression"),
        };
        Ok(format!("(Radical.Expr.{body})"))
    }
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("radicals", [d, qs @ ..]) = op(e)? else {
        bail!("expected a radicand")
    };
    ensure!(qs.len() <= 32, "at most 32 radical queries");
    let mut budget = Budget {
        radicand: 0,
        expanded: 0,
    };
    let d = fractions::term(d, 1, &mut budget.radicand)?;
    let mut operand = |v| budget.compile(v, 1, 1);
    let observations = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            (name @ ("sign" | "value" | "constant" | "coefficient" | "trace" | "norm"), [x]) => {
                format!("(.{name} {})", operand(x)?)
            }
            ("compare", [x, y]) => format!("(.compare {} {})", operand(x)?, operand(y)?),
            _ => bail!("invalid radical query"),
        })
    }))?;
    Ok(format!(
        "(Radical.solve {d}.eval [{}])",
        observations.join(", ")
    ))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    fn read(v: &V) -> Result<String> {
        let term = match op(v)? {
            ("surd", [x, y]) => format!(
                "surd {} {}",
                reference::fraction(x)?,
                reference::fraction(y)?
            ),
            ("add", [x, y]) => format!("add {} {}", read(x)?, read(y)?),
            ("sub", [x, y]) => format!("sub {} {}", read(x)?, read(y)?),
            ("mul", [x, y]) => format!("mul {} {}", read(x)?, read(y)?),
            ("conjugate", [x]) => format!("conjugate {}", read(x)?),
            ("power", [x, k]) => format!("power {} {}", read(x)?, exponent(k)?),
            _ => bail!("unknown quadratic expression"),
        };
        Ok(format!("(Radical.Expr.{term})"))
    }
    let ("radicals", [d, queries @ ..]) = op(e)? else {
        bail!("missing radical data")
    };
    let mut items = vec![];
    for q in queries {
        items.push(match op(q)? {
            ("sign", [x]) => format!("(.sign {})", read(x)?),
            ("compare", [x, y]) => format!("(.compare {} {})", read(x)?, read(y)?),
            ("value", [x]) => format!("(.value {})", read(x)?),
            ("constant", [x]) => format!("(.constant {})", read(x)?),
            ("coefficient", [x]) => format!("(.coefficient {})", read(x)?),
            ("trace", [x]) => format!("(.trace {})", read(x)?),
            ("norm", [x]) => format!("(.norm {})", read(x)?),
            _ => bail!("unknown quadratic observation"),
        });
    }
    Ok(format!(
        "(Radical.reading {} [{}])",
        reference::fraction(d)?,
        items.join(", ")
    ))
}

// (a + b√m)/h with h positive, m = numerator(d) * denominator(d).
pub(crate) struct Number {
    pub(crate) a: Z,
    pub(crate) b: Z,
    pub(crate) h: Z,
}

impl Number {
    pub(crate) fn sum(self, mut y: Self, subtract: bool) -> Self {
        if subtract {
            y.a = -y.a;
            y.b = -y.b;
        }
        Self {
            a: self.a * &y.h + y.a * &self.h,
            b: self.b * &y.h + y.b * &self.h,
            h: self.h * y.h,
        }
    }

    fn product(&self, y: &Self, m: &Z) -> Self {
        Self {
            a: &self.a * &y.a + &self.b * &y.b * m,
            b: &self.a * &y.b + &self.b * &y.a,
            h: &self.h * &y.h,
        }
    }

    fn norm(&self, m: &Z) -> Z {
        &self.a * &self.a - &self.b * &self.b * m
    }

    fn sign(&self, m: &Z) -> Z {
        if self.b.is_zero() || m.is_zero() {
            self.a.signum()
        } else if self.a.is_zero() || self.a.signum() == self.b.signum() {
            self.b.signum()
        } else {
            self.a.signum() * self.norm(m).signum()
        }
    }
}

pub(crate) fn evaluate(e: &V, m: &Z, den: &Z, copies: usize) -> Result<Option<Number>> {
    ensure!(copies <= 128, "radical power too large");
    let child = |x| evaluate(x, m, den, copies);
    let result = match op(e)? {
        ("surd", [a, b]) => {
            let (Some(a), Some(b)) = (fractions::eval(a)?, fractions::eval(b)?) else {
                return Ok(None);
            };
            Number {
                a: a.0 * &b.1 * den,
                b: b.0 * &a.1,
                h: a.1 * b.1 * den,
            }
        }
        (op @ ("add" | "sub" | "mul"), [x, y]) => {
            let (Some(x), Some(y)) = (child(x)?, child(y)?) else {
                return Ok(None);
            };
            if op == "mul" {
                x.product(&y, m)
            } else {
                x.sum(y, op == "sub")
            }
        }
        ("conjugate", [x]) => {
            let Some(v) = child(x)? else { return Ok(None) };
            Number { b: -v.b, ..v }
        }
        ("power", [x, k]) => {
            let n = exponent(k)?;
            let Some(base) = evaluate(x, m, den, copies * n.max(1))? else {
                return Ok(None);
            };
            let one = Number {
                a: Z::one(),
                b: Z::zero(),
                h: Z::one(),
            };
            (0..n).fold(one, |p, _| p.product(&base, m))
        }
        _ => bail!("expected a quadratic expression"),
    };
    Ok(Some(result))
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("radicals", [d, qs @ ..]) = op(e)? else {
        bail!("missing radicand")
    };
    let Some(Fraction(num, den)) = fractions::eval(d)?.filter(|x| !x.0.is_negative()) else {
        return Ok(vec![]);
    };
    let m = num * &den;
    let get = |v| evaluate(v, &m, &den, 1);
    collect(qs.iter().map(|q| {
        let (op, [x, rest @ ..]) = op(q)? else {
            bail!("expected radical query")
        };
        let Some(v) = get(x)? else { return Ok(None) };
        let (n, d) = match (op, rest) {
            ("compare", [y]) => {
                let Some(w) = get(y)? else { return Ok(None) };
                (v.sum(w, true).sign(&m), Z::one())
            }
            ("sign", []) => (v.sign(&m), Z::one()),
            ("constant", []) => (v.a, v.h),
            ("coefficient", []) => (v.b * &den, v.h),
            ("trace", []) => (v.a * 2, v.h),
            ("norm", []) => (v.norm(&m), &v.h * &v.h),
            ("value", []) => {
                let r = m.sqrt();
                if !v.b.is_zero() && &r * &r != m {
                    return Ok(None);
                };
                (v.a + v.b * r, v.h)
            }
            _ => bail!("invalid radical query"),
        };
        let x = Fraction::new(n, d).context("zero radical denominator")?;
        ensure!(
            x.0.bits() <= 8192 && x.1.bits() <= 8192,
            "radical result too large"
        );
        Ok(Some(x))
    }))
}

#[cfg(test)]
mod tests;
