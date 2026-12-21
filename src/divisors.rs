//! Signed divisibility. Rust tests each displayed operand separately.
//! Lean reduces all the conditions to a single gcd or lcm per window.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from distinct defined integer results. commondivisors(s,w,...) searches s through s+w-1 for integers dividing every remaining argument. commonmultiples searches the same range for multiples of every remaining argument. Each query requires integral operands. gcd and lcm are nonnegative. divides(a,b) means b = a times some integer. divides and coprime give 1 if true and 0 otherwise. exactdiv(a,b) gives a/b only for nonzero b and an integral quotient.";
pub(crate) const OPERATORS: &[&str] = &[
    "divisors",
    "commondivisors",
    "commonmultiples",
    "gcd",
    "lcm",
    "divides",
    "coprime",
    "exactdiv",
];

fn width(n: &V) -> Result<usize> {
    let n = small(n)?;
    ensure!((0..=32).contains(&n), "expected a fixed width from 0 to 32");
    Ok(n as usize)
}

fn expression(e: &V, depth: usize, nodes: &mut usize) -> Result<String> {
    ensure!(depth <= 8, "divisibility expression too deep");
    if let Ok((name @ ("gcd" | "lcm" | "divides" | "coprime" | "exactdiv"), [a, b])) = op(e) {
        *nodes += 1;
        return Ok(format!(
            "(.binary .{name} {} {})",
            expression(a, depth + 1, nodes)?,
            expression(b, depth + 1, nodes)?
        ));
    }
    Ok(format!("(.scalar {}.eval)", fractions::term(e, 1, nodes)?))
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("divisors", qs) = op(e)? else {
        bail!("expected divisibility queries")
    };
    ensure!(qs.len() <= 32, "at most 32 divisibility queries");
    let (mut nodes, mut slots) = (0, 0);
    let mut term = |v| expression(v, 1, &mut nodes);
    let queries = collect(qs.iter().map(|q| {
        if let Ok((name @ ("commondivisors" | "commonmultiples"), [a, n, xs @ ..])) = op(q) {
            let mode = if name == "commondivisors" {
                "divisor"
            } else {
                "multiple"
            };
            let w = width(n)?;
            slots += w;
            let start = term(a)?;
            let args = collect(xs.iter().map(&mut term))?.join(", ");
            Ok(format!("(.within .{mode} {start} {w} [{args}])"))
        } else {
            slots += 1;
            Ok(format!("(.value {})", term(q)?))
        }
    }))?;
    ensure!(slots <= 32, "at most 32 positions across all queries");
    Ok(format!("(Divisors.solve [{}])", queries.join(", ")))
}

// Rebuild the operand trees from the decoded wording, reading each leaf
// directly as a partial rational rather than compiling a Fraction.Term.
pub(crate) fn reading(e: &V) -> Result<String> {
    fn operand(x: &V) -> Result<String> {
        let operator = match x[0].as_str() {
            Some("gcd") => ".gcd",
            Some("lcm") => ".lcm",
            Some("divides") => ".divides",
            Some("coprime") => ".coprime",
            Some("exactdiv") => ".exactdiv",
            _ => return Ok(format!("(.scalar {})", reference::fraction(x)?)),
        };
        let [_, u, v] = array(x)? else {
            bail!("expected two integer operands")
        };
        Ok(format!(
            "(.binary {operator} {} {})",
            operand(u)?,
            operand(v)?
        ))
    }
    let ("divisors", qs) = op(e)? else {
        bail!("missing divisibility queries")
    };
    let mut items = vec![];
    for q in qs {
        let mode = match q[0].as_str() {
            Some("commondivisors") => ".divisor",
            Some("commonmultiples") => ".multiple",
            _ => {
                items.push(format!("(.value {})", operand(q)?));
                continue;
            }
        };
        let [_, start, n, rest @ ..] = array(q)? else {
            bail!("expected start and width")
        };
        let row = collect(rest.iter().map(operand))?.join(", ");
        items.push(format!(
            "(.within {mode} {} {} [{row}])",
            operand(start)?,
            width(n)?
        ));
    }
    Ok(format!("(Divisors.reading [{}])", items.join(", ")))
}

fn divides(a: &Z, b: &Z) -> bool {
    if a.is_zero() {
        b.is_zero()
    } else {
        (b % a).is_zero()
    }
}

pub(crate) fn evaluate(e: &V) -> Result<Option<Z>> {
    let Ok((name @ ("gcd" | "lcm" | "divides" | "coprime" | "exactdiv"), [a, b])) = op(e) else {
        return Ok(fractions::eval(e)?.filter(|x| x.1.is_one()).map(|x| x.0));
    };
    let (Some(x), Some(y)) = (evaluate(a)?, evaluate(b)?) else {
        return Ok(None);
    };
    Ok(match name {
        "gcd" => Some(x.gcd(&y)),
        "lcm" => Some(x.lcm(&y)),
        "divides" => Some(Z::from(u8::from(divides(&x, &y)))),
        "coprime" => Some(Z::from(u8::from(x.gcd(&y).is_one()))),
        "exactdiv" => (!y.is_zero() && divides(&y, &x)).then(|| x / y),
        _ => bail!("unknown divisibility operation"),
    })
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("divisors", qs) = op(e)? else {
        bail!("expected divisibility queries")
    };
    let integral = |x| Fraction(x, Z::one());
    let mut results = Vec::new();
    for q in qs {
        if let Ok((name @ ("commondivisors" | "commonmultiples"), [a, n, xs @ ..])) = op(q) {
            let Some(start) = evaluate(a)? else { continue };
            let Some(args) = collect(xs.iter().map(evaluate))?
                .into_iter()
                .collect::<Option<Vec<_>>>()
            else {
                continue;
            };
            for i in 0..width(n)? {
                let z = &start + i;
                if args.iter().all(|x| {
                    if name == "commondivisors" {
                        divides(&z, x)
                    } else {
                        divides(x, &z)
                    }
                }) {
                    results.push(Some(integral(z)));
                }
            }
        } else {
            results.push(evaluate(q)?.map(integral));
        }
    }
    Ok(results)
}

#[cfg(test)]
mod tests;
