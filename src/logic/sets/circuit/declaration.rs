//! Preserve additive constraints on membership bits before lowering to selectors.
//! A failed translation of any conjunct keeps the whole original circuit.
use super::*;
use crate::manifest::{Space, sum};

fn total(xs: &[String]) -> String {
    if xs.len() <= 16 {
        return sum(xs.to_vec());
    }
    sum(xs
        .chunks(8)
        .map(|p| format!("({})", sum(p.to_vec())))
        .collect())
}

pub(in crate::logic) fn conjuncts<'a>(e: &'a V, out: &mut Vec<&'a V>) {
    if e[0] == "and" {
        for c in &e.as_array().unwrap()[1..] {
            conjuncts(c, out);
        }
    } else {
        out.push(e);
    }
}

impl Compiler<'_> {
    // Use the same typed table and public bit order as the general circuit.
    // Inline at most one selector per cell. Nested expressions stay shared
    // in the ordinary lowering.
    fn entries(&mut self, e: &V) -> Option<Vec<String>> {
        let t = self.table(e, 1).ok()?;
        let leaf = |i: Id| match self.program.gates[i] {
            Gate::Bit(k) => Some(format!("b{}", self.program.names.len() - 1 - k)),
            Gate::Literal(b) => Some(u8::from(b).to_string()),
            _ => None,
        };
        t.cells
            .into_iter()
            .map(|i| match self.program.gates[i] {
                Gate::If(x, y, z) => {
                    let (x, y, z) = (leaf(x)?, leaf(y)?, leaf(z)?);
                    Some(match (y.as_str(), z.as_str()) {
                        ("0", "1") => format!("(1-{x})"),
                        (_, "0") => format!("({x}*{y})"),
                        _ => format!("({z}+{x}*({y}-{z}))"),
                    })
                }
                _ => leaf(i),
            })
            .collect()
    }

    fn constraints(&mut self, rules: &[&V]) -> Option<Vec<String>> {
        let mut out = vec![];
        for e in rules {
            match op(e).ok()? {
                (name @ ("exactly" | "atmost" | "atleast"), [a, k]) => {
                    let cmp = match name {
                        "exactly" => "=",
                        "atmost" => "<=",
                        _ => ">=",
                    };
                    out.push(format!(
                        "{}{cmp}{}",
                        total(&self.entries(a)?),
                        small(k).ok()?
                    ));
                }
                (name @ ("eq" | "subset"), [a, b]) => {
                    for (x, y) in self.entries(a)?.into_iter().zip(self.entries(b)?) {
                        if name == "eq" {
                            out.push(format!("{x}={y}"));
                        } else if y != "1" {
                            out.push(format!("{x}<={y}"));
                        }
                    }
                }
                ("flow", [a, spec, s, t, rest @ ..]) => {
                    let graph = self.layout.network(spec).ok()?;
                    let (s, t) = (
                        self.layout.at(graph.vertices, s).ok()?,
                        self.layout.at(graph.vertices, t).ok()?,
                    );
                    if s == t || graph.arcs.is_empty() {
                        return None;
                    }
                    let cells = self.entries(a)?;
                    let k = cells.len() / graph.arcs.len();
                    if k == 0 {
                        return None;
                    }
                    for units in cells.chunks(k) {
                        for w in units.windows(2) {
                            out.push(format!("{}<={}", w[1], w[0]));
                        }
                    }
                    // Conservation at internal vertices and nonnegative
                    // net supply at the source imply the sink balance.
                    for v in 0..self.layout.universes[graph.vertices].len() {
                        if v == t {
                            continue;
                        }
                        let mut incoming = vec![];
                        let mut outgoing = vec![];
                        for (&(i, j), units) in graph.arcs.iter().zip(cells.chunks(k)) {
                            if i == v {
                                outgoing.extend_from_slice(units);
                            }
                            if j == v {
                                incoming.extend_from_slice(units);
                            }
                        }
                        let lhs = total(&outgoing);
                        if v == s
                            && let Some(q) = rest.first()
                        {
                            let q = small(q).ok()?;
                            if q < 0 {
                                out.push("0=1".into());
                            }
                            out.push(format!("{lhs}={}+{q}", total(&incoming)));
                        } else {
                            let cmp = if v == s { ">=" } else { "=" };
                            out.push(format!("{lhs}{cmp}{}", total(&incoming)));
                        }
                    }
                }
                _ => return None,
            }
        }
        Some(out)
    }
}

impl Layout {
    pub(in crate::logic) fn declaration_space(&self, p: &V) -> Option<Space> {
        let mut rules = vec![];
        conjuncts(&p["where"], &mut rules);
        if matches!(p["ask"].as_str(), Some("count" | "classify"))
            && let [slot] = &self.vars[..]
            && slot.shape.1.is_some()
            && let Some(s) = self
                .relation(slot, &rules)
                .or_else(|| self.graph_count(slot, &rules))
        {
            return Some(s);
        }
        let mut space = Space::default();
        for i in 0..self.labels.len() {
            space.range(&format!("b{i}"), 0, 1);
        }
        space.tests = self.compiler().constraints(&rules)?;
        Some(space)
    }

    // Only counts use these bijections. Coordinates of an optimizer or a
    // listing must still refer to the public membership bits.
    fn relation(&self, slot: &Slot, rules: &[&V]) -> Option<Space> {
        let var = j!(["var", slot.name]);
        let (n, k) = self.dims(&slot.shape);
        if n == 0 || k == 0 {
            return None;
        }
        let mut space = Space::default();
        let columns = |e: &V| e[0] == "row" && e[1] == var;
        if let [e] = rules
            && e[0] == "arrange"
            && e[1] == var
        {
            let quotas = &e.as_array()?[2..];
            if quotas.len() == n && quotas.iter().all(|v| *v == 1) {
                // Pick the rank among remaining labels, in public order.
                for i in 0..n {
                    space.range(&format!("r{i}"), 0, (n - i - 1) as i64);
                }
            } else if k == 2 {
                let mut bits = vec![];
                for i in 0..n {
                    bits.push(format!("b{i}"));
                    space.range(&format!("b{i}"), 0, 1);
                }
                space.tests.push(format!("{}={}", total(&bits), quotas[1]));
                space.tests.push(format!("{}+{}={n}", quotas[0], quotas[1]));
            } else {
                return None;
            }
        } else if rules.iter().any(|e| e[0] == "matching" && e[1] == var)
            && rules.iter().all(|e| {
                (e[0] == "matching" && e[1] == var)
                    || (e[0] == "atmost" && columns(&e[1]) && e[2].as_i64().is_some_and(|v| v >= 1))
            })
        {
            let mut used = vec![];
            for i in 0..n {
                // Rank zero skips this row. Positive ranks select an unused column.
                space.range(&format!("r{i}"), 0, k as i64);
                if i > 0 {
                    space.tests.push(format!("r{i}+{}<={k}", total(&used)));
                }
                used.push(format!("min(1,r{i})"));
            }
        } else {
            // A total single-valued relation has one color coordinate per
            // row. Disjoint singleton rows give ordinary disequalities.
            let mut assigned = Set::new();
            for e in rules {
                let row = |a: &V| self.at(&slot.shape.0, &a[2]).ok();
                match op(e).ok()? {
                    ("exactly", [r, q]) if columns(r) && *q == 1 => {
                        assigned.insert(row(r)?);
                    }
                    ("disjoint", [a, b]) if columns(a) && columns(b) => {
                        space.tests.push(format!("c{}!=c{}", row(a)?, row(b)?))
                    }
                    ("coloring", [a, g]) if *a == var && g[0] == "relation" => {
                        assigned.extend(0..n);
                        for edge in &g.as_array()?[3..] {
                            let at = |x: &V| self.at(&slot.shape.0, x).ok();
                            space
                                .tests
                                .push(format!("c{}!=c{}", at(&edge[1])?, at(&edge[2])?));
                        }
                    }
                    ("exactly", [r, q])
                        if *r == j!(["project", ["inverse", var]]) && q.as_u64()? == k as u64 =>
                    {
                        for j in 0..k {
                            let terms = (0..n).map(|i| format!("(c{i}-{j})")).collect::<Vec<_>>();
                            space.tests.push(format!("{}=0", terms.join("*")));
                        }
                    }
                    _ => return None,
                }
            }
            if assigned.len() != n {
                return None;
            }
            for i in 0..n {
                space.range(&format!("c{i}"), 0, k as i64 - 1);
            }
        }
        Some(space)
    }
}
