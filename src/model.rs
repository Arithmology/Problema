//! Public grammar and primary Lean compiler. No candidate influences a model.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Ty {
    Int,
    Bool,
    Label,
}
use Ty::*;
impl Ty {
    pub fn name(self) -> &'static str {
        match self {
            Int => "Int",
            Bool => "Bool",
            Label => "String",
        }
    }
    pub fn of(v: &V) -> Result<Self> {
        match v {
            V::String(_) => Ok(Label),
            V::Bool(_) => Ok(Bool),
            _ => {
                integer(v)?;
                Ok(Int)
            }
        }
    }
}

pub(crate) type Vars = Map<String, (Ty, String)>;
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    Logic,
    Scalar,
    Rational,
    Ratio,
    Finite,
    System,
}
use Kind::*;

pub(crate) struct Model {
    pub kind: Kind,
    pub rational: Option<std::sync::Arc<fractions::Prepared>>,
    pub sets: Option<logic::sets::Layout>,
    pub defs: String,
    pub stmt: String,
    pub vars: Vars,
    pub axes: Vec<(String, Vec<V>)>,
    pub volume: usize,
}

pub(crate) fn projections(names: &[String]) -> Vars {
    names
        .iter()
        .enumerate()
        .map(|(i, name)| {
            let suffix = if i + 1 < names.len() { ".1" } else { "" };
            (
                name.clone(),
                (Int, format!("_row{}{suffix}", ".2".repeat(i))),
            )
        })
        .collect()
}

pub(crate) fn scalar(e: &V) -> Result<String> {
    fn visit(e: &V, depth: usize, n: &mut usize, ty: &str) -> Result<String> {
        *n += 1;
        ensure!(*n <= 63 && depth <= 12, "constraint too large");
        Ok(match op(e)? {
            ("free", []) => format!("{ty}.free"),
            ("le", [a, b]) => {
                integer(a)?;
                integer(b)?;
                format!("({ty}.le {} {})", number(a)?, number(b)?)
            }
            (op @ ("and" | "or" | "except"), [a, b]) => {
                let left = visit(a, depth + 1, n, ty)?;
                let right = visit(b, depth + 1, n, ty)?;
                match op {
                    "or" => format!("(Region.join {left} {right})"),
                    "except" => format!("(Region.meet {left} (Region.exclude {right}))"),
                    _ => format!("({ty}.meet {left} {right})"),
                }
            }
            ("not", [a]) => format!("(Region.exclude {})", visit(a, depth + 1, n, ty)?),
            ("move", [k, a]) => {
                integer(k)?;
                format!("({ty}.move {} {})", number(k)?, visit(a, depth + 1, n, ty)?)
            }
            ("reflect", [a]) => format!("({ty}.reflect {})", visit(a, depth + 1, n, ty)?),
            _ => bail!("invalid integer expression"),
        })
    }
    visit(
        e,
        1,
        &mut 0,
        if unions::active(e) { "Region" } else { "Expr" },
    )
}
pub(crate) fn quadratic_args(e: &V) -> Result<String> {
    let ("quadratic", [a, b, c]) = op(e)? else {
        bail!("expected three quadratic coefficients")
    };
    for v in [a, b, c] {
        integer(v)?;
    }
    Ok(format!("{} {} {}", number(a)?, number(b)?, number(c)?))
}
pub(crate) fn power_args(e: &V) -> Result<String> {
    let ("power", [m, n]) = op(e)? else {
        bail!("expected exponent and target")
    };
    integer(m)?;
    integer(n)?;
    Ok(format!("{} {}", number(m)?, number(n)?))
}
pub(crate) fn predicate(e: &V) -> Result<String> {
    if e[0] == "power" {
        Ok(format!("(power {})", power_args(e)?))
    } else if e[0] == "quadratic" {
        Ok(format!("(quadratic {})", quadratic_args(e)?))
    } else if let ("square", [n]) = op(e)? {
        integer(n)?;
        Ok(format!("(square {})", number(n)?))
    } else {
        Ok(format!("{}.holds", scalar(e)?))
    }
}

pub(crate) fn expression(e: &V, vars: &Vars, ty: Ty) -> Result<String> {
    fn visit(v: &V, vars: &Vars, depth: usize, n: &mut usize) -> Result<(Ty, String)> {
        *n += 1;
        ensure!(depth <= 12 && *n <= 127, "finite expression too large");
        if !v.is_array() {
            return Ok((Ty::of(v)?, literal(v)?));
        }
        let (op, args) = op(v)?;
        match (op, args) {
            ("var", [name]) => return vars.get(string(name)?).cloned().context("unknown variable"),
            ("table", [cols, rows]) => {
                let cols = array(cols)?;
                let rows = array(rows)?;
                ensure!(
                    (1..=12).contains(&cols.len()) && rows.len() <= 64,
                    "invalid table dimensions"
                );
                let cols = collect(cols.iter().map(|a| visit(a, vars, depth + 1, n)))?;
                let mut allowed = vec![];
                for row in rows {
                    let entries = array(row)?;
                    ensure!(entries.len() == cols.len(), "invalid table row");
                    for (x, (ty, _)) in entries.iter().zip(&cols) {
                        ensure!(Ty::of(x)? == *ty, "incorrect column type");
                    }
                    allowed.push(point(collect(entries.iter().map(literal))?));
                }
                let key = point(cols.into_iter().map(|(_, x)| x).collect());
                return Ok((Bool, format!("(decide ({key} ∈ [{}]))", allowed.join(", "))));
            }
            _ => (),
        }
        let children = collect(args.iter().map(|x| visit(x, vars, depth + 1, n)))?;
        let (types, xs): (Vec<_>, Vec<_>) = children.into_iter().unzip();
        let same = types.windows(2).all(|p| p[0] == p[1]);
        let arity = xs.len();
        let pair = |s: &str| format!("({} {s} {})", xs[0], xs[1]);
        let decide = |s: &str| format!("(decide {})", pair(s));
        let b = same && types.first() == Some(&Bool);
        let z = same && types.first() == Some(&Int);
        Ok(match (op, arity) {
            ("if", 3) if types[0] == Bool && types[1] == types[2] => (
                types[1],
                format!("(if {} then {} else {})", xs[0], xs[1], xs[2]),
            ),
            ("distinct", 2..) if same => (Bool, format!("(decide ([{}].Nodup))", xs.join(", "))),
            ("eq" | "ne", 2) if same => (Bool, decide(if op == "eq" { "=" } else { "≠" })),
            ("not", 1) if b => (Bool, format!("(!{})", xs[0])),
            ("implies", 2) if b => (Bool, format!("(!{} || {})", xs[0], xs[1])),
            ("and" | "or", 2..) if b => (
                Bool,
                format!("({})", xs.join(if op == "and" { " && " } else { " || " })),
            ),
            ("add" | "mul", 2..) if z => (
                Int,
                format!("({})", xs.join(if op == "mul" { " * " } else { " + " })),
            ),
            ("abs", 1) if z => (Int, format!("(Int.ofNat (Int.natAbs {}))", xs[0])),
            ("le" | "lt" | "ge" | "gt", 2) if z => (
                Bool,
                decide(match op {
                    "le" => "≤",
                    "lt" => "<",
                    "gt" => ">",
                    _ => "≥",
                }),
            ),
            ("sub", 2) if z => (Int, pair("-")),
            ("mod", 2) if z => {
                ensure!(small(&args[1])? > 0, "expected positive modulus");
                (Int, pair("%"))
            }
            ("min" | "max", 2) if z => (Int, format!("({op} {} {})", xs[0], xs[1])),
            _ => bail!("invalid finite expression or operand types"),
        })
    }
    let (found, text) = visit(e, vars, 1, &mut 0)?;
    ensure!(found == ty, "incorrect expression type");
    Ok(text)
}

impl Model {
    pub fn new(p: &V, symbolic: bool) -> Result<Self> {
        Self::compile(p, symbolic, &mut None)
    }

    pub(crate) fn compile(
        p: &V,
        symbolic: bool,
        cached: &mut Option<std::sync::Arc<fractions::Prepared>>,
    ) -> Result<Self> {
        if has(p, "booleans") || has(p, "sets") {
            return logic::model(p);
        }
        if p["where"][0] == "ratios" {
            return ratios::model(p);
        }
        if fractions::finite(&p["where"]) {
            return fractions::model(p, symbolic, cached);
        }
        let q = string(&p["ask"])?;
        let kind = if has(p, "integers") {
            System
        } else if has(p, "domains") {
            Finite
        } else {
            Scalar
        };
        let mut keys = vec!["ask", "where"];
        match kind {
            Logic | Rational | Ratio => unreachable!(),
            System => keys.push("integers"),
            Finite => keys.push("domains"),
            Scalar => (),
        }
        match q {
            "one" | "unique" | "all" | "count" | "classify" => (),
            "min" | "max" => {
                if kind != Scalar {
                    keys.push("cost")
                }
            }
            "prove-le" if kind == Scalar => {
                keys.push("bound");
                integer(&p["bound"])?;
            }
            "prove" if kind != Scalar => keys.push("claim"),
            _ => bail!("unknown question"),
        }
        fields(p, &keys)?;
        let mut m = Model {
            kind,
            rational: None,
            sets: None,
            vars: Vars::new(),
            defs: String::new(),
            stmt: String::new(),
            axes: vec![],
            volume: 1,
        };
        if kind == Scalar {
            let pred = predicate(&p["where"])?;
            let (query, target) = match q {
                "prove-le" => {
                    let b = number(&p["bound"])?;
                    (
                        format!("(.prove (fun x => x ≤ {b}))"),
                        format!("(Ask.prove (∀ x, {pred} x → x ≤ {b}))"),
                    )
                }
                "min" | "max" => (
                    format!("(.{q} id)"),
                    format!(
                        "(Ask.optimize {pred} {})",
                        if q == "min" { "id" } else { "(fun x => -x)" }
                    ),
                ),
                "classify" => (".classifyInt".into(), format!("(Ask.classify {pred})")),
                _ => (format!(".{q}"), format!("(Ask.{q} {pred})")),
            };
            m.defs = format!("def compiled := Meaning.mk (X := Int) none {pred} {query}\n");
            m.stmt = target;
            return Ok(m);
        }
        let mut names = if kind == System {
            let xs = array(&p["integers"])?;
            ensure!(!xs.is_empty(), "expected integer variables");
            collect(xs.iter().map(|x| Ok(string(x)?.to_owned())))?
        } else {
            sorted(&p["domains"])?
                .into_iter()
                .map(str::to_owned)
                .collect()
        };
        ensure!(names.len() <= 12, "too many variables");
        names.sort();
        ensure!(names.windows(2).all(|w| w[0] != w[1]), "duplicate variable");
        m.vars = projections(&names);
        let interval_count =
            kind == Finite && names.len() == 1 && q == "count" && p["where"] == true;
        let mut spaces = vec![];
        let mut predicates = vec![];
        for name in names {
            variable(&name)?;
            if kind == System {
                continue;
            }
            let axis = &p["domains"][&name];
            let (ty, field) = m.vars.get_mut(&name).unwrap();
            let mut values = vec![];
            if axis.is_array() {
                let a = array(axis)?;
                ensure!(a.len() <= 64, "too many values");
                if let Some(v) = a.first() {
                    *ty = Ty::of(v)?
                }
                for x in a {
                    ensure!(
                        index(x).is_none() && Ty::of(x)? == *ty,
                        "mixed or parameterized explicit domain"
                    );
                    ensure!(!values.contains(x), "duplicate domain value");
                    values.push(x.clone());
                }
                let xs = format!(
                    "([{}] : List {})",
                    collect(a.iter().map(literal))?.join(", "),
                    ty.name()
                );
                spaces.push(format!("(Domain.ofList {xs} (by decide))"));
                predicates.push(format!("({field} ∈ {xs})"));
            } else {
                fields(axis, &["range"])?;
                let [l, h] = array(&axis["range"])? else {
                    bail!("expected inclusive endpoints")
                };
                integer(l)?;
                integer(h)?;
                if !symbolic {
                    let (lo, hi) = (small(l)?, small(h)?);
                    if hi - lo >= limits::STATES as i128 {
                        ensure!(interval_count, "interval too large");
                        // Symbolic interval. Only retain endpoints for diagnostic probes.
                        values = vec![value(lo), value(hi)];
                    } else {
                        values = (lo..=hi).map(value).collect();
                    }
                }
                let (lo, hi) = (number(l)?, number(h)?);
                spaces.push(format!("(Domain.interval {lo} {hi})"));
                predicates.push(format!("({lo} ≤ {field} ∧ {field} ≤ {hi})"));
            }
            if !symbolic {
                m.volume =
                    limits::volume(m.volume, values.len()).context("finite product too large")?;
            }
            m.axes.push((name, values));
        }
        let row = m.row();
        let rule = expression(&p["where"], &m.vars, Bool)?;
        let scope = if kind == System {
            m.defs = format!("def feasible (_row : {row}) : Prop := {rule} = true\n");
            "none feasible"
        } else {
            let space = spaces
                .into_iter()
                .rev()
                .reduce(|b, a| format!("({a}.product {b})"))
                .unwrap_or_else(|| "(Domain.ofList [()] (by decide))".into());
            let membership = if predicates.is_empty() {
                "_row ∈ [()]".into()
            } else {
                predicates.join(" ∧ ")
            };
            // Equality of a row takes one instance for each axis. Lean stops at
            // 128 nested goals, which ten axes exceed.
            let instances = if m.axes.len() > 9 {
                "set_option synthInstance.maxSize 1024\n"
            } else {
                ""
            };
            m.defs = format!(
                "set_option maxRecDepth 32768\nset_option maxHeartbeats 1500000\n{instances}def test (_row : {row}) : Bool := {rule}\ndef inDomain (_row : {row}) : Prop := {membership}\ndef feasible (_row : {row}) : Prop := inDomain _row ∧ test _row = true\ndef solutions := {space}.restrict test\n"
            );
            "(some inDomain) (fun r => test r = true)"
        };
        let (query, target) = match q {
            "min" | "max" => {
                let cost = expression(&p["cost"], &m.vars, Int)?;
                let signed = if q == "max" {
                    "-(objective _row)"
                } else if kind == System {
                    "(objective _row)"
                } else {
                    "objective _row"
                };
                m.defs += &format!(
                    "def objective (_row : {row}) : Int := {cost}\ndef cost (_row : {row}) : Int := {signed}\n"
                );
                (
                    format!("(.{q} objective)"),
                    "(Ask.optimize feasible cost)".into(),
                )
            }
            "prove" => {
                let claim = expression(&p["claim"], &m.vars, Bool)?;
                if kind == System {
                    m.defs += &format!("def claim (_row : {row}) : Prop := {claim} = true\n");
                    (
                        "(.prove claim)".into(),
                        "(Ask.prove (∀ x, feasible x → claim x))".into(),
                    )
                } else {
                    m.defs += &format!("def claim (_row : {row}) : Bool := {claim}\n");
                    (
                        "(.prove (fun r => claim r = true))".into(),
                        "(Ask.prove (∀ x, feasible x → claim x = true))".into(),
                    )
                }
            }
            "classify" if kind == System => {
                (".classifySize".into(), "(classifySize feasible)".into())
            }
            "classify" => (".classify".into(), "(Domain.classify feasible)".into()),
            _ => (format!(".{q}"), format!("(Ask.{q} feasible)")),
        };
        m.defs += &format!("def compiled := Meaning.mk {scope} {query}\n");
        m.stmt = target;
        Ok(m)
    }
    pub fn row(&self) -> String {
        if self.vars.is_empty() {
            return "Unit".into();
        }
        self.vars
            .values()
            .map(|(ty, _)| ty.name())
            .collect::<Vec<_>>()
            .join(" × ")
    }
    pub fn witness(&self, row: &V) -> Result<String> {
        if self.kind == Logic {
            if let Some(l) = &self.sets {
                return logic::witness(self, &l.encode(row)?);
            }
            return logic::witness(self, row);
        }
        if matches!(self.kind, Rational | Ratio) {
            return fractions::witness(row);
        }
        if self.kind == Scalar {
            return number(row);
        }
        fields(
            row,
            &self.vars.keys().map(String::as_str).collect::<Vec<_>>(),
        )?;
        Ok(point(collect(self.vars.iter().map(|(k, (ty, _))| {
            if self.kind == System {
                return crate::systems::numeral(&int(&row[k])?);
            }
            ensure!(Ty::of(&row[k])? == *ty, "wrong coordinate type");
            literal(&row[k])
        }))?))
    }
}
