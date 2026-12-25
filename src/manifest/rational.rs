//! Request the exact image of a single rational coordinate. Products encode
//! unions, so neither repeated observations nor multiple witnesses add values.
use super::*;
pub(crate) mod registered;
mod statistics;

pub(super) fn image(e: &V) -> Result<V> {
    let mut vars = j!({"x":"rational"});
    let mut definitions = Default::default();
    let mut given = serde_json::Map::new();
    let constraints: Vec<_> = if ratios::several(e) {
        proportion(e, &mut vars)?
            .into_iter()
            .map(|x| format!("{x}=0"))
            .collect()
    } else if e[0] == "ratios" {
        ratio(&e[1], &mut vars)?
            .into_iter()
            .map(|x| format!("{x}=0"))
            .collect()
    } else if regression::several(e) {
        // A single system keeps its equations apart. A union of systems
        // multiplies their sums of squares.
        let d = statistics::design(e, &mut vars)?;
        definitions = d.definitions;
        match &d.systems[..] {
            [] => vec!["0*x+1=0".into()],
            [one] => one.iter().map(|r| format!("{r}=0")).collect(),
            all => vec![format!(
                "{}=0",
                all.iter().map(|s| squares(s)).collect::<Vec<_>>().join("*")
            )],
        }
    } else {
        let fs = factors(e, &mut vars)?;
        definitions = fs.definitions;
        given = fs.given;
        // The conditional factors form a system with their condition. A union
        // with the other factors multiplies both residuals of that system.
        let residuals = |all: bool| {
            let fs = fs.factors.iter().filter(move |f| all || !f.conditional);
            fs.map(|f| f.residual.as_str())
        };
        let every = residuals(true).collect::<Vec<_>>();
        let first = if every.is_empty() {
            "0*x+1=0".into()
        } else {
            format!("{}=0", every.join("*"))
        };
        let rest = fs.condition.iter().map(|c| {
            let fs = residuals(false).chain([c.as_str()]);
            format!("{}=0", fs.collect::<Vec<_>>().join("*"))
        });
        // Equations of auxiliary coordinates hold beside the union.
        let equations = fs.equations.iter().cloned();
        [first].into_iter().chain(rest).chain(equations).collect()
    };
    let mut doc = j!({"version":1,"unknowns":vars,"constraints":constraints,"goal":{"image":"x"}});
    if !definitions.is_empty() {
        doc["definitions"] = definitions.into();
    }
    if !given.is_empty() {
        doc["given"] = given.into();
    }
    Ok(doc)
}

pub(super) fn factors(e: &V, vars: &mut V) -> Result<registered::Factors> {
    Ok(match e[0].as_str() {
        Some("values") => image_factors(collect(op(e)?.1.iter().map(term))?)?.into(),
        Some("regression") if regression::several(e) => {
            let d = statistics::design(e, vars)?;
            let mut out: registered::Factors = d
                .systems
                .iter()
                .map(|s| squares(s))
                .collect::<Vec<_>>()
                .into();
            out.definitions = d.definitions;
            out
        }
        Some("regression" | "probabilities" | "moments") => {
            image_factors(statistics::observations(e)?)?.into()
        }
        _ => {
            let f = fragments::find(e).context("unregistered rational family")?;
            (f.manifest)(e, vars)?
        }
    })
}

// A system holds exactly when the squares of its equations add up to zero.
fn squares(system: &[String]) -> String {
    let terms = system.iter().map(|r| format!("({r})^2")).collect();
    format!("({})", sum(terms))
}

// Products of input coefficients can exceed the 48-digit literal bound.
// Write integers in base 10^30 without rounding or evaluating a query.
fn coefficient(n: &Z) -> String {
    if n.to_string().len() <= 48 {
        return n.to_string();
    }
    let base = Z::from(10).pow(30);
    let (a, b) = n.div_mod_floor(&base);
    format!("({}*10^30+{b})", coefficient(&a))
}

fn image_factors(terms: Vec<Q>) -> Result<Vec<String>> {
    let mut factors = vec![];
    let mut bytes = 0;
    for Q(n, d) in terms {
        // A zero denominator must give a nonzero constant polynomial,
        // even in the indeterminate 0/0 case.
        if d == "0" {
            continue;
        }
        let f = if d == "1" {
            format!("(x-{n})")
        } else if d.bytes().all(|c| c.is_ascii_digit())
            || n.parse::<Z>().is_ok_and(|x| !x.is_zero())
        {
            format!("(x*{d}-{n})")
        } else {
            format!("(x*{d}-({}*{n}+{}))", nonzero(&d), zero(&d))
        };
        bytes += f.len();
        ensure!(bytes <= 1_900_000, "rational image exceeds manifest limits");
        factors.push(f);
    }
    Ok(factors)
}

// A term is an integer expression divided by a nonnegative integer
// expression. Denominator zero is the sole representation of undefined.
#[derive(Clone)]
struct Q(String, String);
fn zero(x: &str) -> String {
    format!("max(0,1-abs({x}))")
}
fn nonzero(x: &str) -> String {
    if x.bytes().all(|c| c.is_ascii_digit()) {
        u8::from(x != "0").to_string()
    } else {
        format!("min(1,abs({x}))")
    }
}
fn denominator(a: &str, b: &str) -> String {
    if let (Ok(x), Ok(y)) = (a.parse::<Z>(), b.parse::<Z>()) {
        coefficient(&(x * y))
    } else {
        product(a, b)
    }
}
fn product(a: &str, b: &str) -> String {
    match (a, b) {
        ("1", _) => b.into(),
        (_, "1") => a.into(),
        _ => format!("({a}*{b})"),
    }
}
pub(super) fn compare(op: &str, a: &str, b: &str) -> String {
    match op {
        "eq" => zero(&format!("{a}-{b}")),
        "ne" => nonzero(&format!("{a}-{b}")),
        "gt" | "lt" => {
            let (x, y) = if op == "gt" { (a, b) } else { (b, a) };
            format!("min(1,max(0,{x}-{y}))")
        }
        "ge" | "le" => {
            let (x, y) = if op == "ge" { (a, b) } else { (b, a) };
            format!("min(1,max(0,1+{x}-{y}))")
        }
        _ => unreachable!(),
    }
}
impl Q {
    fn cross(&self, b: &Self) -> (String, String) {
        (product(&self.0, &b.1), product(&b.0, &self.1))
    }
    fn combine(&self, op: &str, b: &Self) -> Result<Self> {
        if self.1 == "0" || b.1 == "0" {
            return Ok(Q("0".into(), "0".into()));
        }
        if self.1 == b.1 && matches!(op, "add" | "sub") {
            let sign = if op == "add" { "+" } else { "-" };
            return Ok(Q(format!("({}{sign}{})", self.0, b.0), self.1.clone()));
        }
        let (x, y) = self.cross(b);
        let d = denominator(&self.1, &b.1);
        let out = match op {
            "add" => Q(format!("({x}+{y})"), d),
            "sub" => Q(format!("({x}-{y})"), d),
            "mul" => Q(product(&self.0, &b.0), d),
            "min" | "max" => Q(format!("{op}({x},{y})"), d),
            _ => bail!("unsupported rational operator"),
        };
        ensure!(
            out.0.len() + out.1.len() <= 65536,
            "rational expression expansion limit"
        );
        Ok(out)
    }
}
fn term(e: &V) -> Result<Q> {
    if e.is_number() {
        return Ok(Q(number_text(e), "1".into()));
    }
    Ok(match op(e)? {
        ("when", [test, t]) => {
            let (cmp, [a, b]) = op(test)? else {
                bail!("invalid guard")
            };
            let (a, b) = (term(a)?, term(b)?);
            let (x, y) = a.cross(&b);
            let Q(n, d) = term(t)?;
            Q(
                n,
                product(
                    &d,
                    &product(&compare(cmp, &x, &y), &nonzero(&denominator(&a.1, &b.1))),
                ),
            )
        }
        (name @ ("abs" | "neg"), [x]) => {
            let Q(n, d) = term(x)?;
            Q(
                if name == "abs" {
                    format!("abs({n})")
                } else {
                    format!("(0-{n})")
                },
                d,
            )
        }
        ("div", [a, b]) => {
            // A closed denominator is an input coefficient. Preserve the
            // numerator and never evaluate a candidate observation.
            let Q(n, d) = term(a)?;
            let Some(f) = fractions::eval(b)? else {
                return Ok(Q("0".into(), "0".into()));
            };
            let sign = if f.0.is_negative() {
                format!("(0-{n})")
            } else {
                n
            };
            Q(
                product(&sign, &coefficient(&f.1)),
                denominator(&d, &coefficient(&f.0.abs())),
            )
        }
        (name, [a, b]) => term(a)?.combine(name, &term(b)?)?,
        _ => bail!("invalid rational term"),
    })
}

fn fresh(vars: &mut V) -> Result<String> {
    let c = ('a'..='z')
        .find(|c| *c != 'i' && !has(vars, &c.to_string()))
        .context("too many rational unknowns and inverse witnesses")?
        .to_string();
    vars[&c] = j!("rational");
    Ok(c)
}

fn ratio_text(q: &fractions::Fraction) -> String {
    if q.1.is_one() {
        number_text(&value(&q.0))
    } else {
        format!("(({})/{})", q.0, q.1)
    }
}

// Coefficients over the letters, then the constant.
fn linear_text(q: &[fractions::Fraction], letters: &[String]) -> String {
    let mut parts: Vec<_> = q
        .iter()
        .zip(letters)
        .filter(|(c, _)| !c.0.is_zero())
        .map(|(c, l)| product(&ratio_text(c), l))
        .collect();
    if let Some(c) = q.get(letters.len()).filter(|c| !c.0.is_zero()) {
        parts.push(ratio_text(c));
    }
    if parts.is_empty() {
        "0".into()
    } else {
        format!("({})", parts.join("+"))
    }
}

// Several unknowns get letters of their own, and the observation adds the
// equation x = quantity. Every letter also appears with coefficient zero in
// that equation, so a letter that only occurs in a false atom stays declared.
fn proportion(e: &V, vars: &mut V) -> Result<Vec<String>> {
    let names = ratios::unknowns(e)?;
    let letters = collect(names.iter().map(|_| fresh(vars)))?;
    let cover: String = letters.iter().map(|l| format!("+0*{l}")).collect();
    let Some(q) = ratios::affine(&e[2][1], &names)?.numeric()? else {
        return Ok(vec![format!("(0*x+1{cover})")]);
    };
    let mut eqs = proportion_tree(&e[1], &names, &letters, vars)?;
    eqs.push(format!("(x-{}{cover})", linear_text(&q, &letters)));
    Ok(eqs)
}

fn proportion_tree(
    e: &V,
    names: &[String],
    letters: &[String],
    vars: &mut V,
) -> Result<Vec<String>> {
    let (kind, [a, b]) = op(e)? else {
        bail!("expected binary ratio formula")
    };
    if kind != "eq" {
        let l = proportion_tree(a, names, letters, vars)?;
        let r = proportion_tree(b, names, letters, vars)?;
        if kind == "and" {
            return Ok([l, r].concat());
        }
        ensure!(l.len() * r.len() <= 256, "ratio expansion limit");
        return Ok(l
            .iter()
            .flat_map(|x| r.iter().map(move |y| format!("({x}*{y})")))
            .collect());
    }
    let parts = (
        ratios::affine(&a[1], names)?.numeric()?,
        ratios::affine(&a[2], names)?.numeric()?,
        fractions::eval(b)?,
    );
    let (Some(num), Some(den), Some(rate)) = parts else {
        return Ok(vec!["(0*x+1)".into()]);
    };
    if den.iter().all(|c| c.0.is_zero()) {
        return Ok(vec!["(0*x+1)".into()]);
    }
    let d = linear_text(&den, letters);
    let mut eqs = vec![format!(
        "({}-{}+0*x)",
        linear_text(&num, letters),
        product(&ratio_text(&rate), &d)
    )];
    if den[..letters.len()].iter().any(|c| !c.0.is_zero()) {
        let inv = fresh(vars)?;
        eqs.push(format!("({inv}*{d}-1)"));
    }
    Ok(eqs)
}

// A fresh inverse witness rules out a pole in its own branch.
// Conjunction concatenates equations. Disjunction multiplies each pair
// of residuals: every product vanishes iff one whole branch holds.
fn ratio(e: &V, vars: &mut V) -> Result<Vec<String>> {
    let (kind, [a, b]) = op(e)? else {
        bail!("expected binary ratio formula")
    };
    if kind != "eq" {
        let (mut l, r) = (ratio(a, vars)?, ratio(b, vars)?);
        if kind == "and" {
            l.extend(r);
            return Ok(l);
        }
        ensure!(l.len() * r.len() <= 256, "ratio expansion limit");
        return Ok(l
            .iter()
            .flat_map(|x| r.iter().map(move |y| format!("({x}*{y})")))
            .collect());
    }
    let (c, d) = ratios::coefficients(&a[1]);
    let (f, g) = ratios::coefficients(&a[2]);
    let [Some(c), Some(d), Some(f), Some(g), Some(rate)] = [
        fractions::eval(&c)?,
        fractions::eval(&d)?,
        fractions::eval(&f)?,
        fractions::eval(&g)?,
        fractions::eval(b)?,
    ] else {
        return Ok(vec!["(0*x+1)".into()]);
    };
    let text = |q: &fractions::Fraction| {
        if q.1.is_one() {
            number_text(&value(&q.0))
        } else {
            format!("(({})/{})", q.0, q.1)
        }
    };
    let affine =
        |a: &fractions::Fraction, b: &fractions::Fraction| match (a.0.is_zero(), b.0.is_zero()) {
            (true, _) => text(b),
            (false, true) => product(&text(a), "x"),
            _ => format!("({}+{})", product(&text(a), "x"), text(b)),
        };
    let num = affine(&c, &d);
    let den = affine(&f, &g);
    if f.0.is_zero() && g.0.is_zero() {
        return Ok(vec!["(0*x+1)".into()]);
    }
    let mut eqs = vec![format!("({num}-{}+0*x)", product(&text(&rate), &den))];
    if !f.0.is_zero() {
        let inv = ('a'..='z')
            .find(|c| *c != 'i' && !has(vars, &c.to_string()))
            .context("too many rational inverse witnesses")?
            .to_string();
        vars[&inv] = j!("rational");
        eqs.push(format!("({inv}*{den}-1)"));
    }
    Ok(eqs)
}
