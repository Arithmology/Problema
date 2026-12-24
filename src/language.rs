//! Controlled wording. Parsing never interprets text as Lean.
use super::*;
use model::Model;

const INFIX: [(&str, &str); 14] = [
    ("eq", "="),
    ("ne", "!="),
    ("lt", "<"),
    ("gt", ">"),
    ("le", "<="),
    ("ge", ">="),
    ("add", "+"),
    ("sub", "-"),
    ("mul", "*"),
    ("div", "/"),
    ("mod", "mod"),
    ("and", "and"),
    ("or", "or"),
    ("implies", "implies"),
];
const RATIOS: &str =
    "Let $x be any rational number. An equation with an undefined quotient is false.";
const PROPORTIONS: &str = "Choose $x as the observed value at any rational assignment of the other variables. An equation with an undefined quotient is false.";
const REGRESSION: &str = "Fit an affine line by weighted least squares. Choose $x from distinct defined results shared by every minimizing line. Weights must be defined and nonnegative with positive total. Both measurements must be defined at every positive weight.";
const DESIGN: &str = "Fit an affine function of the listed predictors by weighted least squares. Choose $x from distinct defined results shared by every minimizing fit. Coefficient j multiplies the j-th listed predictor. Weights must be defined and nonnegative with positive total. Every measurement must be defined at every positive weight.";
const MOMENTS: &str = "Choose $x from distinct defined population moments. Weights must be defined and nonnegative with positive total. Values must be defined at every positive weight.";
const PROBABILITY: &str = "Choose $x from distinct defined probabilities and independence indicators (1 if true, 0 if false). Weights must be defined and nonnegative. Conditioning requires positive mass.";
const RATIONAL: &str =
    "Choose $x from the distinct defined rational values. Division by zero gives no value.";
const QUESTIONS: [(&str, &str); 5] = [
    ("one", "Find one solution."),
    ("unique", "Find the unique solution."),
    ("all", "Find every solution."),
    ("count", "Count the solutions."),
    ("classify", "Classify the solution set."),
];
fn x() -> V {
    j!(["var", "x"])
}
fn integer_rule(e: &V) -> Result<V> {
    Ok(match op(e)? {
        ("free", []) => j!(true),
        ("le", [a, b]) => j!(["le", ["mul", a, x()], b]),
        ("square", [n]) => j!(["eq", ["mul", x(), x()], n]),
        ("power", [m, n]) => j!(["eq", ["pow", x(), m], n]),
        ("quadratic", [a, b, c]) => {
            j!(["eq", ["add", ["mul", a, x(), x()], ["mul", b, x()], c], 0])
        }
        (op @ ("and" | "or" | "except"), [a, b]) => j!([op, integer_rule(a)?, integer_rule(b)?]),
        ("not", [a]) => j!(["not", integer_rule(a)?]),
        ("move", [k, a]) => j!(["shift", k, integer_rule(a)?]),
        ("reflect", [a]) => j!(["reflect", integer_rule(a)?]),
        _ => bail!("unknown integer rule"),
    })
}
fn show(e: &V) -> Result<String> {
    if !e.is_array() {
        return Ok(e.to_string());
    }
    let (name, args) = op(e)?;
    match (name, args) {
        ("var", [v]) => return Ok("$".to_owned() + string(v)?),
        ("table", [cols, rows]) => {
            return Ok(format!(
                "allowed([{}], {})",
                collect(array(cols)?.iter().map(show))?.join(", "),
                spaced(rows)
            ));
        }
        _ => (),
    }
    let parts = collect(args.iter().map(show))?;
    if let Some((_, symbol)) = INFIX.iter().find(|(k, _)| *k == name) {
        Ok(format!("({})", parts.join(&format!(" {symbol} "))))
    } else {
        Ok(format!("{name}({})", parts.join(", ")))
    }
}
pub fn render(p: &V) -> Result<String> {
    external(p)?;
    Model::new(p, false)?;
    wording(p)
}
fn endpoint(v: &V) -> String {
    v.as_str().map_or_else(|| v.to_string(), str::to_owned)
}
pub(crate) fn wording(p: &V) -> Result<String> {
    let mut lines = vec![];
    let rule = if has(p, "sets") {
        lines.push("Choose sets and relations.".into());
        let schema = &p["sets"];
        for name in sorted(&schema["universes"])? {
            lines.push(format!(
                "Universe {name} is {}.",
                spaced(&schema["universes"][name])
            ));
        }
        for decl in array(&schema["variables"])? {
            let v = collect(array(decl)?.iter().map(string))?;
            lines.push(format!(
                "Let ${} be a subset of {}.",
                v[0],
                v[1..].join(" times ")
            ));
        }
        p["where"].clone()
    } else if has(p, "booleans") {
        lines.push("Choose a Boolean assignment.".into());
        for v in array(&p["booleans"])? {
            lines.push(format!("Let ${} be a bit.", string(v)?));
        }
        p["where"].clone()
    } else if has(p, "integers") {
        lines.push("Choose an integer assignment.".into());
        for v in array(&p["integers"])? {
            lines.push(format!("Let {}{} be any integer.", "$", string(v)?));
        }
        p["where"].clone()
    } else if has(p, "domains") {
        lines.push("Choose a named assignment.".into());
        for name in sorted(&p["domains"])? {
            let d = &p["domains"][name];
            let values = if d.is_array() {
                spaced(d)
            } else {
                let [a, b] = array(&d["range"])? else {
                    bail!("invalid range")
                };
                format!("{}..{}", endpoint(a), endpoint(b))
            };
            lines.push(format!("Let {}{name} range over {values}.", "$"));
        }
        p["where"].clone()
    } else if ratios::several(&p["where"]) {
        lines.push(PROPORTIONS.into());
        lines.push(format!("Observe $x = {}.", show(&p["where"][2][1])?));
        p["where"][1].clone()
    } else if p["where"][0] == "ratios" {
        lines.push(RATIOS.into());
        p["where"][1].clone()
    } else if let Some(f) = fragments::find(&p["where"]) {
        lines.push(f.wording.into());
        p["where"].clone()
    } else if p["where"][0] == "regression" {
        lines.push(
            if regression::several(&p["where"]) {
                DESIGN
            } else {
                REGRESSION
            }
            .into(),
        );
        p["where"].clone()
    } else if p["where"][0] == "moments" {
        lines.push(MOMENTS.into());
        p["where"].clone()
    } else if p["where"][0] == "probabilities" {
        lines.push(PROBABILITY.into());
        p["where"].clone()
    } else if p["where"][0] == "values" {
        lines.push(RATIONAL.into());
        p["where"].clone()
    } else {
        lines.push("Let $x be any integer.".into());
        integer_rule(&p["where"])?
    };
    lines.push(format!("Require {}.", show(&rule)?));
    lines.push(match string(&p["ask"])? {
        q @ ("min" | "max") => format!(
            "{} {} over the solutions.",
            if q == "min" { "Minimize" } else { "Maximize" },
            show(p.get("cost").unwrap_or(&x()))?
        ),
        "prove" | "prove-le" => {
            let claim = p
                .get("claim")
                .cloned()
                .unwrap_or_else(|| j!(["le", x(), p["bound"]]));
            format!("Prove {} for every solution.", show(&claim)?)
        }
        q => QUESTIONS
            .iter()
            .find(|(k, _)| *k == q)
            .context("invalid question")?
            .1
            .into(),
    });
    Ok(lines.join("\n"))
}

fn tokens(mut text: &str) -> Result<Vec<&str>> {
    let mut out = vec![];
    while !text.trim_start().is_empty() {
        text = text.trim_start();
        let data = text.as_bytes();
        let mut i = 1;
        match data[0] {
            b'"' => {
                while i < data.len() && data[i] != b'"' {
                    if data[i] == b'\\' {
                        i += 1;
                    }
                    i += 1;
                }
                ensure!(i < data.len(), "unclosed string");
                i += 1;
            }
            b'$' => {
                while i < data.len()
                    && !data[i].is_ascii_whitespace()
                    && !b",()[]".contains(&data[i])
                {
                    i += 1;
                }
            }
            b'a'..=b'z' => {
                while i < data.len() && data[i].is_ascii_lowercase() {
                    i += 1;
                }
            }
            b'-' | b'0'..=b'9' => {
                while i < data.len() && data[i].is_ascii_digit() {
                    i += 1;
                }
            }
            b'!' | b'=' | b'>' | b'<' if data.get(1) == Some(&b'=') => i += 1,
            v => ensure!(b"=<>+*/(),[]".contains(&v), "invalid expression token"),
        }
        out.push(&text[..i]);
        text = &text[i..];
    }
    out.reverse();
    Ok(out)
}

fn parse_expr(text: &str) -> Result<V> {
    fn expr(ts: &mut Vec<&str>, depth: usize) -> Result<V> {
        ensure!(depth <= 26, "wording too deep");
        let first = ts.pop().context("missing expression")?;
        if let Some(v) = first.strip_prefix('$') {
            return Ok(j!(["var", v]));
        }
        if first == "true" || first == "false" || b"\"-0123456789".contains(&first.as_bytes()[0]) {
            return decode(first);
        }
        if first == "(" {
            let left = expr(ts, depth + 1)?;
            let symbol = ts.pop().context("missing operator")?;
            let op = INFIX
                .iter()
                .find(|(_, s)| *s == symbol)
                .context("invalid infix")?
                .0;
            let mut xs = vec![j!(op), left, expr(ts, depth + 1)?];
            while ts.last() == Some(&symbol) {
                ts.pop();
                xs.push(expr(ts, depth + 1)?);
            }
            ensure!(ts.pop() == Some(")"), "expected closing parenthesis");
            return Ok(V::Array(xs));
        }
        let (mut xs, end) = if first == "[" {
            (vec![], "]")
        } else {
            let registered = fragments::FAMILIES
                .iter()
                .any(|f| f.operators.contains(&first));
            ensure!(
                matches!(
                    first,
                    "allowed"
                        | "values"
                        | "probabilities"
                        | "moments"
                        | "regression"
                        | "predictors"
                        | "coefficient"
                        | "slope"
                        | "intercept"
                        | "predict"
                        | "residual"
                        | "mse"
                        | "rss"
                        | "rsquared"
                        | "expectation"
                        | "variance"
                        | "covariance"
                        | "chance"
                        | "independent"
                        | "event"
                        | "when"
                        | "neg"
                        | "pow"
                        | "member"
                        | "set"
                        | "relation"
                        | "pair"
                        | "empty"
                        | "full"
                        | "intersection"
                        | "union"
                        | "difference"
                        | "complement"
                        | "product"
                        | "inverse"
                        | "compose"
                        | "project"
                        | "row"
                        | "disjoint"
                        | "function"
                        | "coloring"
                        | "paths"
                        | "path"
                        | "flow"
                        | "arcs"
                        | "matching"
                        | "cut"
                        | "crossing"
                        | "connected"
                        | "acyclic"
                        | "tree"
                        | "permutation"
                        | "arrange"
                        | "subset"
                        | "atleast"
                        | "atmost"
                        | "exactly"
                        | "size"
                        | "cells"
                        | "iff"
                        | "xor"
                        | "weights"
                        | "distinct"
                        | "not"
                        | "if"
                        | "abs"
                        | "min"
                        | "max"
                        | "except"
                        | "shift"
                        | "reflect"
                ) || registered,
                "invalid operator"
            );
            ensure!(ts.pop() == Some("("), "expected opening parenthesis");
            (
                vec![j!(if first == "allowed" { "table" } else { first })],
                ")",
            )
        };
        if ts.last() != Some(&end) {
            xs.push(expr(ts, depth + 1)?);
            while ts.last() == Some(&",") {
                ts.pop();
                xs.push(expr(ts, depth + 1)?);
            }
        }
        ensure!(ts.pop() == Some(end), "unexpected token");
        Ok(V::Array(xs))
    }
    let mut ts = tokens(text)?;
    let v = expr(&mut ts, 1)?;
    ensure!(ts.is_empty(), "extra expression tokens");
    Ok(v)
}

fn integer(e: &V) -> Result<V> {
    if e == true {
        return Ok(j!(["free"]));
    }
    Ok(match op(e)? {
        ("eq", [term, n]) if *term == j!(["mul", x(), x()]) => j!(["square", n]),
        ("eq", [term, n]) if term[0] == "pow" => {
            let ("pow", [var, m]) = op(term)? else {
                bail!("invalid power")
            };
            ensure!(*var == x(), "wrong base");
            j!(["power", m, n])
        }
        ("eq", [term, z]) if z == 0 => {
            let rule = j!(["quadratic", term[1][1], term[2][1], term[3]]);
            ensure!(integer_rule(&rule)? == *e, "invalid quadratic equation");
            rule
        }
        ("le", [term, b]) => {
            let ("mul", [a, var]) = op(term)? else {
                bail!("invalid affine term")
            };
            ensure!(*var == x(), "wrong coordinate");
            j!(["le", a, b])
        }
        (op @ ("and" | "or" | "except"), [a, b]) => j!([op, integer(a)?, integer(b)?]),
        ("not", [a]) => j!(["not", integer(a)?]),
        ("shift", [k, a]) => j!(["move", k, integer(a)?]),
        ("reflect", [a]) => j!(["reflect", integer(a)?]),
        _ => bail!("invalid single-variable constraint"),
    })
}
fn between<'a>(s: &'a str, left: &str, right: &str) -> Result<&'a str> {
    s.strip_prefix(left)
        .and_then(|v| v.strip_suffix(right))
        .context("invalid wording")
}
pub fn parse(text: &str) -> Result<V> {
    decode_wording(text, false)
}
pub(crate) fn decode_wording(text: &str, template: bool) -> Result<V> {
    decode_checked(text, template, None)
}

pub(crate) fn decode_checked(text: &str, template: bool, validated: Option<&V>) -> Result<V> {
    ensure!(text.len() <= 4 * limits::BYTES, "wording too large");
    let lines = text.split('\n').collect::<Vec<_>>();
    let [start, domains @ .., rule, question] = lines.as_slice() else {
        bail!("missing question")
    };
    let mut p = j!({});
    match *start {
        "Choose sets and relations." => {
            let mut u = j!({});
            let mut vs = vec![];
            for line in domains {
                if line.starts_with("Universe ") {
                    let (name, xs) = between(line, "Universe ", ".")?
                        .split_once(" is ")
                        .context("invalid universe")?;
                    ensure!(!has(&u, name), "duplicate universe");
                    u[name] = decode(xs)?;
                } else {
                    let (name, axes) = between(line, "Let $", ".")?
                        .split_once(" be a subset of ")
                        .context("invalid set declaration")?;
                    let mut decl = vec![j!(name)];
                    decl.extend(axes.split(" times ").map(|v| j!(v)));
                    vs.push(V::Array(decl));
                }
            }
            p["sets"] = j!({"universes":u,"variables":vs});
        }
        "Choose a Boolean assignment." => {
            p["booleans"] = V::Array(collect(
                domains
                    .iter()
                    .map(|l| Ok(j!(between(l, "Let $", " be a bit.")?))),
            )?);
        }
        "Choose an integer assignment." => {
            p["integers"] = V::Array(collect(
                domains
                    .iter()
                    .map(|l| Ok(j!(between(l, "Let $", " be any integer.")?))),
            )?);
        }
        "Choose a named assignment." => {
            p["domains"] = j!({});
            for l in domains {
                let (name, values) = between(l, "Let $", ".")?
                    .split_once(" range over ")
                    .context("invalid variable")?;
                ensure!(!has(&p["domains"], name), "repeated variable");
                let endpoint = |x: &str| {
                    if template && x.starts_with('$') {
                        Ok(j!(x))
                    } else {
                        decode(x)
                    }
                };
                p["domains"][name] = if values.starts_with('[') {
                    decode(values)?
                } else {
                    let (lo, hi) = values.split_once("..").context("invalid range")?;
                    j!({"range":[endpoint(lo)?,endpoint(hi)?]})
                };
            }
        }
        "Let $x be any integer."
        | RATIONAL
        | RATIOS
        | PROBABILITY
        | MOMENTS
        | REGRESSION
        | DESIGN
            if domains.is_empty() => {}
        PROPORTIONS if domains.len() == 1 => {}
        _ if domains.is_empty() && fragments::FAMILIES.iter().any(|f| f.wording == *start) => {}
        _ => bail!("unknown problem language"),
    }
    let named = has(&p, "sets") || has(&p, "booleans") || has(&p, "domains") || has(&p, "integers");
    let e = parse_expr(between(rule, "Require ", ".")?)?;
    p["where"] = if *start == RATIOS {
        j!(["ratios", e])
    } else if *start == PROPORTIONS {
        let q = parse_expr(between(domains[0], "Observe $x = ", ".")?)?;
        j!(["ratios", e, ["observe", q]])
    } else if named
        || *start == RATIONAL
        || *start == PROBABILITY
        || *start == MOMENTS
        || *start == REGRESSION
        || *start == DESIGN
        || fragments::FAMILIES.iter().any(|f| f.wording == *start)
    {
        e
    } else {
        integer(&e)?
    };
    if question.starts_with("Minimize ") || question.starts_with("Maximize ") {
        let min = question.starts_with("Minimize ");
        p["ask"] = j!(if min { "min" } else { "max" });
        let cost = parse_expr(between(
            question,
            if min { "Minimize " } else { "Maximize " },
            " over the solutions.",
        )?)?;
        if named {
            p["cost"] = cost
        } else {
            ensure!(cost == x(), "invalid cost")
        }
    } else if question.starts_with("Prove ") {
        let claim = parse_expr(between(question, "Prove ", " for every solution.")?)?;
        if named {
            p["ask"] = j!("prove");
            p["claim"] = claim;
        } else {
            let ("le", [var, b]) = op(&claim)? else {
                bail!("invalid claim")
            };
            ensure!(*var == x(), "invalid claim");
            p["ask"] = j!("prove-le");
            p["bound"] = b.clone();
        }
    } else {
        p["ask"] = j!(QUESTIONS
            .iter()
            .find(|(_, s)| s == question)
            .context("invalid question")?
            .0);
    }
    if let Some(expected) = validated {
        ensure!(
            &p == expected,
            "fidelity wording changes the public problem"
        );
    } else if !template {
        Model::new(&p, false)?;
    }
    ensure!(wording(&p)? == text, "noncanonical wording");
    Ok(p)
}
pub fn read_text(path: &Path) -> Result<String> {
    use std::io::Read;
    let mut text = String::new();
    std::fs::File::open(path)?
        .take(4 * limits::BYTES as u64 + 2)
        .read_to_string(&mut text)?;
    if text.ends_with('\n') {
        text.pop();
    }
    ensure!(text.len() <= 4 * limits::BYTES, "wording too large");
    Ok(text)
}
