//! Finite sets and binary relations. One decision variable per possible
//! member, including each ordered pair. Expressions introduce no free bits.
use super::*;
mod circuit;
mod reading;
pub(crate) mod reform;
use model::Ty;
pub(crate) use reading::meaning;

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct Shape(String, Option<String>);

struct Slot {
    name: String,
    shape: Shape,
    offset: usize,
    len: usize,
}
pub(crate) struct Layout {
    universes: Map<String, Vec<V>>,
    vars: Vec<Slot>,
    pub labels: Vec<V>,
}

impl Layout {
    pub fn new(p: &V) -> Result<Self> {
        let spec = &p["sets"];
        fields(spec, &["universes", "variables"])?;
        let mut layout = Self {
            universes: Map::new(),
            vars: vec![],
            labels: vec![],
        };
        let universes = obj(&spec["universes"])?;
        let variables = array(&spec["variables"])?;
        ensure!(
            universes.len() <= 32 && variables.len() <= 32,
            "too many set declarations"
        );
        for (name, values) in universes {
            variable(name)?;
            let xs = array(values)?;
            ensure!(xs.len() <= 128, "universe too large");
            for (i, x) in xs.iter().enumerate() {
                ensure!(
                    index(x).is_none() && Ty::of(x)? == Ty::of(&xs[0])? && !xs[..i].contains(x),
                    "expected distinct, fixed members of one type"
                );
                literal(x)?;
            }
            layout.universes.insert(name.clone(), xs.to_vec());
        }
        for decl in variables {
            let (name, axes) = array(decl)?.split_first().context("missing set name")?;
            let name = string(name)?;
            variable(name)?;
            ensure!(
                !layout.vars.iter().any(|v| v.name == name),
                "duplicate set name"
            );
            let shape = layout.axes(axes)?;
            let (m, n) = layout.dims(&shape);
            let offset = layout.labels.len();
            ensure!(offset + m * n <= 128, "at most 128 membership bits");
            for a in &layout.universes[&shape.0] {
                if let Some(y) = &shape.1 {
                    for b in &layout.universes[y] {
                        layout.labels.push(j!([name, a, b]));
                    }
                } else {
                    layout.labels.push(j!([name, a]));
                }
            }
            layout.vars.push(Slot {
                name: name.to_owned(),
                shape,
                offset,
                len: m * n,
            });
        }
        Ok(layout)
    }

    fn axes(&self, args: &[V]) -> Result<Shape> {
        ensure!(
            (1..=2).contains(&args.len()),
            "expected one or two universes"
        );
        let axis = |v: &V| -> Result<String> {
            let k = string(v)?;
            ensure!(self.universes.contains_key(k), "unknown universe {k}");
            Ok(k.to_owned())
        };
        Ok(Shape(axis(&args[0])?, args.get(1).map(axis).transpose()?))
    }
    pub fn declaration(&self, name: &V, s: &Shape) -> V {
        match &s.1 {
            Some(b) => j!([name, s.0, b]),
            None => j!([name, s.0]),
        }
    }
    fn dims(&self, s: &Shape) -> (usize, usize) {
        (
            self.universes[&s.0].len(),
            s.1.as_ref().map_or(1, |b| self.universes[b].len()),
        )
    }
    fn var(&self, v: &V) -> Result<&Slot> {
        self.vars
            .iter()
            .find(|x| v == &x.name)
            .context("unknown set or relation")
    }
    fn at(&self, name: &str, v: &V) -> Result<usize> {
        self.universes[name]
            .iter()
            .position(|x| x == v)
            .context("member outside universe")
    }
    fn position(&self, s: &Shape, entry: &[V]) -> Result<(usize, usize)> {
        match (&s.1, entry) {
            (None, [x]) => Ok((self.at(&s.0, x)?, 0)),
            (Some(b), [x, y]) => Ok((self.at(&s.0, x)?, self.at(b, y)?)),
            _ => bail!("wrong membership arity"),
        }
    }

    // Public assignments list actual members. The inverse rejects foreign
    // members, duplicates and extra fields, but accepts any listing order.
    pub fn encode(&self, row: &V) -> Result<V> {
        fields(
            row,
            &self
                .vars
                .iter()
                .map(|x| x.name.as_str())
                .collect::<Vec<_>>(),
        )?;
        let mut out = j!({});
        for i in 0..self.labels.len() {
            out[format!("m{i}")] = j!(false);
        }
        for slot in &self.vars {
            for member in array(&row[&slot.name])? {
                let args = if slot.shape.1.is_some() {
                    array(member)?
                } else {
                    std::slice::from_ref(member)
                };
                let (i, j) = self.position(&slot.shape, args)?;
                let k = format!(
                    "m{}",
                    slot.offset + limits::cell(i, j, self.dims(&slot.shape).1)
                );
                ensure!(out[&k] == false, "duplicate set member");
                out[k] = j!(true);
            }
        }
        Ok(out)
    }

    pub fn decode(&self, bits: &V) -> V {
        let mut out = j!({});
        for v in &self.vars {
            let mut members = vec![];
            for i in v.offset..v.offset + v.len {
                if bits[format!("m{i}")] == true {
                    let tag = &self.labels[i];
                    members.push(if v.shape.1.is_some() {
                        j!([tag[1], tag[2]])
                    } else {
                        tag[1].clone()
                    });
                }
            }
            out[&v.name] = V::Array(members);
        }
        out
    }

    pub(super) fn group(&self, weights: &[V]) -> V {
        let mut ws = vec![j!("weights")];
        for v in &self.vars {
            let mut cells = vec![j!("cells")];
            cells.extend_from_slice(&weights[v.offset..v.offset + v.len]);
            ws.push(V::Array(cells));
        }
        V::Array(ws)
    }

    // Only search for a witness here. The diagnostic must still pass
    // both proof checkers against the two independent set readings.
    pub fn observe(&self, p: &V, row: &V) -> Result<V> {
        let bits = self.encode(row)?;
        let program = self.program(p)?;
        let mut out: Vec<bool> = vec![];
        for gate in program.gates {
            out.push(match gate {
                Gate::Bit(i) => bits[&program.names[program.names.len() - 1 - i]] == true,
                Gate::Literal(b) | Gate::Guard(_, Some(b)) => b,
                Gate::Guard(_, None) => bail!("unexpected parameter"),
                Gate::If(x, y, z) => out[if out[x] { y } else { z }],
            });
        }
        let mut value_at = j!({"scope":true,"rule":out[program.root]});
        if out[program.root] {
            if let Some(i) = program.claim {
                value_at["claim"] = j!(out[i]);
            }
            if has(p, "cost") {
                let mut sum = Z::zero();
                for (w, name) in self.weights(p)?.iter().zip(&program.names) {
                    if bits[name] == true {
                        sum += int(w)?;
                    }
                }
                value_at["cost"] = value(sum);
            }
        }
        Ok(value_at)
    }

    // A coefficient can charge a whole set, or each cell separately.
    pub fn weights(&self, p: &V) -> Result<Vec<V>> {
        let mut result = vec![];
        match op(&p["cost"])? {
            ("size", [v]) => {
                let ("var", [name]) = op(v)? else {
                    bail!("expected a declared set for size")
                };
                self.var(name)?;
                for slot in &self.vars {
                    result.extend(std::iter::repeat_n(
                        j!(i32::from(name == &slot.name)),
                        slot.len,
                    ));
                }
            }
            ("weights", ws) => {
                ensure!(
                    ws.len() == self.vars.len(),
                    "one coefficient per set or relation"
                );
                for (slot, w) in self.vars.iter().zip(ws) {
                    if w.is_array() {
                        let ("cells", xs) = op(w)? else {
                            bail!("expected cell weights")
                        };
                        ensure!(xs.len() == slot.len, "wrong number of cell weights");
                        for x in xs {
                            integer(x)?;
                        }
                        result.extend_from_slice(xs);
                    } else {
                        integer(w)?;
                        result.extend(std::iter::repeat_n(w.clone(), slot.len));
                    }
                }
            }
            _ => bail!("expected size or weights"),
        }
        Ok(result)
    }
}

#[cfg(test)]
mod arrangement_tests;
#[cfg(test)]
mod graph_tests;
#[cfg(test)]
mod network_tests;
#[cfg(test)]
mod tests;
