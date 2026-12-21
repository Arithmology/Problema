//! Compile questions into the formal Nietslov v1 grammar before search.
//! Only the mathematical declaration crosses the wire. The original question
//! determines how to read a verified answer back in its own coordinates.
use super::*;
use model::Model;
mod answer;
mod integer;
mod parts;
pub use parts::{manifest_parts, manifest_parts_answer};
mod rational;

pub use answer::manifest_answer;
pub(crate) use rational::registered;

/// Declare a question for Nietslov. Reject unsupported reductions atomically.
pub fn manifest(problem: &V) -> Result<V> {
    external(problem)?;
    Model::new(problem, false)?;
    declaration(problem)
}

pub(crate) fn declaration(p: &V) -> Result<V> {
    let doc = if fractions::finite(&p["where"]) || p["where"][0] == "ratios" {
        rational::image(&p["where"])?
    } else if integer::square_image(p)? {
        j!({"version":1,"unknowns":{"x":"rational"},"constraints":[format!("x^2={}",number_text(&p["where"][1]))],"goal":{"image":"x"}})
    } else {
        space(p)?.document(string(&p["ask"])?)?
    };
    ensure!(
        serde_json::to_vec(&doc)?.len() <= 2_097_152,
        "manifest exceeds 2 MiB"
    );
    Ok(doc)
}

fn space(p: &V) -> Result<Space> {
    if has(p, "booleans")
        && matches!(p["ask"].as_str(), Some("count" | "classify"))
        && p["where"][0] == "and"
    {
        // Keep conjuncts separate so independent clauses can leave the frontier.
        let mut symbols = Symbols::default();
        let mut s = Space::default();
        for (i, key) in array(&p["booleans"])?.iter().enumerate() {
            let name = format!("b{i}");
            symbols.names.insert(string(key)?.into(), name.clone());
            s.range(&name, 0, 1);
        }
        if symbols.require(&p["where"], &mut s).is_ok() {
            return Ok(s);
        }
    }
    if has(p, "sets") || has(p, "booleans") {
        logic::manifest_space(p)
    } else if has(p, "domains") {
        finite(p)
    } else {
        integer::space(p)
    }
}

#[derive(Default)]
pub(crate) struct Space {
    // Primary axes are in source order. The remaining unknowns are
    // functional auxiliaries and contribute no independent choices.
    axes: Vec<(String, V)>,
    pub(crate) gates: Vec<(String, String)>,
    pub(crate) tests: Vec<String>,
    pub(crate) cost: String,
    cells: Vec<linear::Interval>,
    period: Map<String, Z>,
}

impl Space {
    pub(crate) fn range(&mut self, name: &str, a: i64, b: i64) {
        let domain = if a > b {
            self.tests.push("0=1".into());
            j!([0])
        } else {
            j!(format!("{a}..{b}"))
        };
        self.axes.push((name.into(), domain));
    }

    fn uses_mask(&self, ask: &str) -> bool {
        ask == "all" || !self.cells.is_empty() || !self.period.is_empty()
    }

    fn document(&self, ask: &str) -> Result<V> {
        let mut unknowns = j!({});
        let mut tests = vec![];
        let mask = self.uses_mask(ask);
        let pair = ask == "unique" && !mask;
        for prefix in if pair { &["l", "r"][..] } else { &[""][..] } {
            for (name, domain) in &self.axes {
                unknowns[format!("{prefix}{name}")] = domain.clone();
            }
            for (name, expr) in &self.gates {
                unknowns[format!("{prefix}{name}")] = j!("0..1");
                tests.push(format!("{prefix}{name}={}", rename(expr, prefix)));
            }
            tests.extend(self.tests.iter().map(|t| rename(t, prefix)));
        }
        if obj(&unknowns)?.is_empty() {
            unknowns["unit"] = j!([0]);
        }
        // Two feasible rows have maximum squared distance zero iff exactly
        // one row exists. Empty optimization spaces never establish existence.
        let goal = if mask {
            j!({"sum":self.mask(&mut unknowns,&mut tests)?})
        } else {
            match ask {
                "one" => j!({"minimizer":"0"}),
                "unique" => {
                    let ds = self
                        .axes
                        .iter()
                        .map(|(x, _)| format!("(l{x}-r{x})^2"))
                        .collect::<Vec<_>>();
                    j!({"maximizer":sum(ds)})
                }
                "count" | "classify" | "prove" | "prove-le" => j!({"count":"all"}),
                "min" => j!({"minimizer":self.cost}),
                "max" => j!({"maximizer":self.cost}),
                _ => bail!("unknown question"),
            }
        };
        Ok(j!({"version":1,"unknowns":unknowns,"constraints":tests,"goal":goal}))
    }

    // One bit per point in mixed-radix order. Factor 2^index by axis so
    // the exporter never visits the product or tests a candidate assignment.
    fn mask(&self, unknowns: &mut V, tests: &mut Vec<String>) -> Result<String> {
        let mut stride = 1;
        let mut factors = vec![];
        for (x, domain) in self.axes.iter().rev() {
            let axis = values(domain)?;
            let next =
                limits::volume(stride, axis.len()).context("solution mask exceeds 4096 points")?;
            if axis == [0, 1] {
                factors.push(format!("(1+{}*{x})", (Z::one() << stride) - 1));
            } else if domain.is_string() && axis.len() > 1 {
                // In a range, form 2^(stride * offset) one binary digit
                // at a time. This also keeps large listings logarithmic.
                let mut digits = vec![format!("({})", axis[0])];
                for i in 0..=(axis.len() - 1).ilog2() {
                    let b = 1usize << i;
                    let bit = format!("d{}", factors.len());
                    unknowns[&bit] = j!("0..1");
                    digits.push(format!("{b}*{bit}"));
                    factors.push(format!("(1+{}*{bit})", (Z::one() << (stride * b)) - 1));
                }
                tests.push(format!("{x}={}", sum(digits)));
            } else if axis.len() > 1 {
                let mut terms = vec![];
                for (i, n) in axis.iter().enumerate() {
                    let bit = Z::one() << (stride * i);
                    terms.push(format!("{bit}*max(0,1-abs({x}-({n})))"));
                }
                factors.push(format!("({})", sum(terms)));
            }
            stride = next;
        }
        Ok(if factors.is_empty() {
            "1".into()
        } else {
            factors.join("*")
        })
    }
}

fn values(domain: &V) -> Result<Vec<i64>> {
    if let Some((a, b)) = domain.as_str().and_then(|s| s.split_once("..")) {
        let (a, b) = (a.parse::<i64>()?, b.parse::<i64>()?);
        ensure!(
            a.abs_diff(b) < limits::STATES as u64,
            "solution mask exceeds 4096 points"
        );
        Ok((a..=b).collect())
    } else {
        Ok(serde_json::from_value(domain.clone())?)
    }
}

// Limit the depth of left-associated additions without changing terms.
pub(crate) fn balanced_sum(xs: &[String]) -> String {
    if xs.len() <= 8 {
        return sum(xs.to_vec());
    }
    let (a, b) = xs.split_at(xs.len() / 2);
    format!("({})+({})", balanced_sum(a), balanced_sum(b))
}

pub(crate) fn sum(terms: Vec<String>) -> String {
    if terms.is_empty() {
        "0".into()
    } else {
        terms.join("+")
    }
}

// Expressions below have only generated identifiers and these builtins.
fn rename(s: &str, prefix: &str) -> String {
    if prefix.is_empty() {
        return s.into();
    }
    let mut out = String::new();
    let mut tail = s;
    while let Some(i) = tail.find(|c: char| c.is_ascii_alphabetic()) {
        out.push_str(&tail[..i]);
        tail = &tail[i..];
        let end = tail
            .find(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .unwrap_or(tail.len());
        if !tail[end..].starts_with('(') {
            out.push_str(prefix)
        }
        out.push_str(&tail[..end]);
        tail = &tail[end..];
    }
    out + tail
}

// Keep single-letter names for ordinary algebra. Use a disjoint namespace
// for Unicode, long or reserved names. Labels share a codebook across axes.
#[derive(Default)]
struct Symbols {
    names: Map<String, String>,
    labels: Map<String, i64>,
}
impl Symbols {
    fn name(&mut self, k: &str) -> String {
        let i = self.names.len();
        self.names
            .entry(k.into())
            .or_insert_with(|| {
                if k.len() == 1 && k.as_bytes()[0].is_ascii_alphabetic() && k != "i" {
                    k.into()
                } else {
                    format!("v{i}")
                }
            })
            .clone()
    }
    fn literal(&mut self, v: &V) -> Result<i64> {
        if let Some(b) = v.as_bool() {
            return Ok(i64::from(b));
        }
        if let Some(s) = v.as_str() {
            let i = self.labels.len() as i64;
            return Ok(*self.labels.entry(s.into()).or_insert(i));
        }
        v.as_i64().context("coordinate outside signed 64-bit range")
    }
    fn term(&mut self, v: &V) -> Result<String> {
        if !v.is_array() {
            return Ok(if v.is_number() {
                number_text(v)
            } else {
                self.literal(v)?.to_string()
            });
        }
        let (op, args) = op(v)?;
        if let ("var", [x]) = (op, args) {
            return Ok(self.name(string(x)?));
        }
        let xs = collect(args.iter().map(|x| self.term(x)))?;
        let (a, b) = (
            xs.first().context("missing manifest operand")?,
            xs.get(1).map_or("", String::as_str),
        );
        Ok(match op {
            "add" => format!("({})", xs.join("+")),
            "mul" => format!("({})", xs.join("*")),
            "sub" => format!("({a}-{b})"),
            "abs" | "min" | "max" | "mod" => format!("{op}({})", xs.join(",")),
            "and" | "or" => format!(
                "{}({})",
                if op == "and" { "min" } else { "max" },
                xs.join(",")
            ),
            "not" => format!("(1-{a})"),
            "implies" => format!("max(1-{a},{b})"),
            "if" => format!("({a}*{b}+(1-{a})*{})", xs[2]),
            "eq" | "ne" | "le" | "lt" | "ge" | "gt" => rational::compare(op, a, b),
            _ => bail!("unsupported nested manifest expression {op}"),
        })
    }

    fn predicate(&mut self, e: &V, neg: bool) -> Result<String> {
        if let Some(b) = e.as_bool() {
            return Ok(format!("{}=1", u8::from(b ^ neg)));
        }
        let (op, args) = op(e)?;
        Ok(match (op, args) {
            ("not", [x]) => self.predicate(x, !neg)?,
            ("and" | "or", _) => {
                let join = if (op == "and") ^ neg { " & " } else { " | " };
                format!(
                    "({})",
                    collect(args.iter().map(|x| self.predicate(x, neg)))?.join(join)
                )
            }
            ("distinct", _) if !neg => format!(
                "all_different({})",
                collect(args.iter().map(|x| self.term(x)))?.join(",")
            ),
            ("table", [cols, rows]) => {
                let cols = collect(array(cols)?.iter().map(|v| self.term(v)))?;
                let mut cases = vec![];
                for row in array(rows)? {
                    let mut fields = vec![];
                    for (col, val) in cols.iter().zip(array(row)?) {
                        fields.push(format!(
                            "{col}{}{}",
                            if neg { "!=" } else { "=" },
                            self.term(val)?
                        ));
                    }
                    cases.push(format!(
                        "({})",
                        fields.join(if neg { " | " } else { " & " })
                    ));
                }
                if cases.is_empty() {
                    format!("{}=1", u8::from(neg))
                } else {
                    format!("({})", cases.join(if neg { " & " } else { " | " }))
                }
            }
            ("eq" | "ne" | "le" | "lt" | "ge" | "gt", [a, b]) => {
                let sign = match op {
                    "eq" => ["=", "!="],
                    "ne" => ["!=", "="],
                    "le" => ["<=", ">"],
                    "lt" => ["<", ">="],
                    "ge" => [">=", "<"],
                    _ => [">", "<="],
                }[usize::from(neg)];
                format!("{}{sign}{}", self.term(a)?, self.term(b)?)
            }
            _ => format!("{}={}", self.term(e)?, u8::from(!neg)),
        })
    }
    fn require(&mut self, e: &V, s: &mut Space) -> Result<()> {
        if e[0] == "and" {
            for child in op(e)?.1 {
                self.require(child, s)?
            }
        } else if e != true {
            s.tests.push(self.predicate(e, false)?);
        }
        Ok(())
    }
    fn finish(mut self, p: &V, mut s: Space) -> Result<Space> {
        self.require(&p["where"], &mut s)?;
        if let Some(c) = p.get("cost") {
            s.cost = self.term(c)?
        }
        if let Some(c) = p.get("claim") {
            s.tests.push(self.predicate(c, true)?);
        }
        Ok(s)
    }
}
fn number_text(v: &V) -> String {
    if v.to_string().starts_with('-') {
        format!("({v})")
    } else {
        v.to_string()
    }
}
fn finite(p: &V) -> Result<Space> {
    let mut s = Space::default();
    let mut syms = Symbols::default();
    // A single interval is in bijection with (offset, slack) in N².
    if matches!(p["ask"].as_str(), Some("count" | "classify"))
        && p["where"] == true
        && let [name] = sorted(&p["domains"])?.as_slice()
        && let Some(r) = p["domains"][name].get("range")
        && let width = int(&r[1])? - int(&r[0])?
        && width >= Z::from(limits::STATES)
    {
        s.axes = vec![("x".into(), j!("natural")), ("y".into(), j!("natural"))];
        s.tests.push(format!("x+y={width}"));
        return Ok(s);
    }
    for k in sorted(&p["domains"])? {
        let x = syms.name(k);
        let d = &p["domains"][k];
        if let Some(r) = d.get("range") {
            s.range(&x, syms.literal(&r[0])?, syms.literal(&r[1])?);
        } else {
            let ns = collect(array(d)?.iter().map(|v| syms.literal(v)))?;
            if ns.is_empty() {
                s.range(&x, 1, 0)
            } else {
                s.axes.push((x, j!(ns)))
            }
        }
    }
    syms.finish(p, s)
}
