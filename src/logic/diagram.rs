//! Reduced ordered decision diagrams. 0 and 1 are terminals. Each application
//! and each residual subproblem is proved once, independent of incoming paths.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Node {
    bit: usize,
    low: Id,
    high: Id,
}

#[derive(Clone)]
struct Stats {
    count: Z,
    best: Option<Z>,
    high: bool,
}

pub(super) struct Diagram {
    pub names: Vec<String>,
    layout: Option<sets::Layout>,
    nodes: Vec<Node>,
    unique: Map<Node, Id>,
    applications: Map<[Id; 3], (Id, usize)>,
    cache: Map<(usize, Id), Stats>,
    weights: Vec<Z>,
    neg: bool,
    optimize: bool,
    pub root: Id,
    pub violation: Option<Id>,
    pub code: String,
}

const BUDGET: usize = 8192;

#[derive(Debug)]
pub(crate) struct DiagramLimit(&'static str);

impl std::fmt::Display for DiagramLimit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "diagram {} limit exceeded", self.0)
    }
}

impl std::error::Error for DiagramLimit {}

impl Diagram {
    fn fork(&mut self, bit: usize, low: Id, high: Id) -> Result<Id> {
        if low == high {
            return Ok(low);
        }
        let node = Node { bit, low, high };
        if let Some(id) = self.unique.get(&node) {
            return Ok(*id);
        }
        ensure!(self.nodes.len() < BUDGET, DiagramLimit("node"));
        let id = self.nodes.len() + 2;
        self.nodes.push(node);
        self.unique.insert(node, id);
        self.code += &format!("def d{id} := Logic.fork {bit} d{low} d{high}\n");
        Ok(id)
    }
    fn node(&self, id: Id) -> Option<Node> {
        id.checked_sub(2).map(|k| self.nodes[k])
    }
    fn children(&self, id: Id, bit: usize) -> (Id, Id, String) {
        if let Some(n) = self.node(id).filter(|n| n.bit == bit) {
            (n.low, n.high, "rfl".into())
        } else {
            (id, id, format!("(Logic.skip {bit} d{id})"))
        }
    }
    fn apply(&mut self, args: [Id; 3]) -> Result<(Id, usize)> {
        if let Some(hit) = self.applications.get(&args) {
            return Ok(*hit);
        }
        let [p, a, b] = args;
        let (r, proof) = if p == 0 {
            (b, format!("Logic.selectFalse d{a} d{b}"))
        } else if p == 1 {
            (a, format!("Logic.selectTrue d{a} d{b}"))
        } else if a == b {
            (a, format!("Logic.same d{p} d{a}"))
        } else if a == 1 && b == 0 {
            (p, format!("Logic.identity d{p}"))
        } else if let Some(Node {
            bit,
            low: 0,
            high: 1,
        }) = self.node(p)
            && limits::ordered_split(
                bit,
                self.node(b).map(|n| n.bit),
                self.node(a).map(|n| n.bit),
            )
        {
            (
                self.fork(bit, b, a)?,
                format!("Logic.selectBit {bit} d{a} d{b}"),
            )
        } else {
            let i = args
                .iter()
                .filter_map(|&id| self.node(id).map(|n| n.bit))
                .max()
                .unwrap();
            let [(p0, p1, hp), (a0, a1, ha), (b0, b1, hb)] = args.map(|v| self.children(v, i));
            let (l, lo) = self.apply([p0, a0, b0])?;
            let (h, hi) = self.apply([p1, a1, b1])?;
            let r = self.fork(i, l, h)?;
            let (_, _, hr) = self.children(r, i);
            (
                r,
                format!(
                    "@Logic.distribute {i} d{p} d{a} d{b} d{r} d{l} d{h} d{p0} d{p1} d{a0} d{a1} d{b0} d{b1} {hp} {ha} {hb} a{lo} a{hi} {hr}"
                ),
            )
        };
        let idx = self.applications.len();
        ensure!(idx < BUDGET, DiagramLimit("application"));
        self.code += &format!("theorem a{idx} : Logic.mux d{p} d{a} d{b} = d{r} := {proof}\n");
        self.applications.insert(args, (r, idx));
        Ok((r, idx))
    }

    pub fn build(p: &V) -> Result<Self> {
        let prog = Program::new(p)?;
        let neg = p["ask"] == "max";
        let ws = if has(p, "cost") {
            collect(weights(p)?.iter().map(int))?
        } else {
            vec![]
        };
        let mut d = Self {
            names: prog.names,
            layout: layout(p)?,
            nodes: vec![],
            unique: Map::new(),
            applications: Map::new(),
            cache: Map::new(),
            weights: ws,
            neg,
            optimize: has(p, "cost"),
            root: 0,
            violation: None,
            code: "def d0 := Logic.const false\ndef d1 := Logic.const true\n".into(),
        };
        let mut ids = vec![];
        for (i, g) in prog.gates.into_iter().enumerate() {
            let (id, proof) = match g {
                Gate::Literal(b) => (usize::from(b), "rfl".into()),
                Gate::Guard(_, Some(b)) => (usize::from(b), "rfl".into()),
                Gate::Guard(_, None) => bail!("symbolic guard in concrete diagram"),
                Gate::Bit(bit) => (d.fork(bit, 0, 1)?, format!("Logic.bit {bit}")),
                Gate::If(x, y, z) => {
                    let (r, t) = d.apply([ids[x], ids[y], ids[z]])?;
                    (r, format!("Logic.combine e{x} e{y} e{z} a{t}"))
                }
            };
            ids.push(id);
            d.code += &format!("theorem e{i} : _g{i} = d{id} := {proof}\n");
        }
        d.root = ids[prog.root];
        d.violation = prog.violation.map(|i| ids[i]);
        d.code += &format!("theorem reduced : rule = d{} := e{}\n", d.root, prog.root);
        if let Some(i) = prog.violation {
            d.code += &format!(
                "theorem bad : Logic.mux rule (Logic.mux assertion d0 d1) d0 = d{} := e{i}\n",
                ids[i]
            );
        }
        Ok(d)
    }

    // Work on (remaining bits, node), since a shared node can be reached
    // after different numbers of skipped variables.
    fn stats(&mut self, n: usize, id: Id) -> Result<Stats> {
        if let Some(s) = self.cache.get(&(n, id)) {
            return Ok(s.clone());
        }
        let result = if n == 0 {
            ensure!(id <= 1, "unordered diagram");
            let leaf = if id == 0 { "zero" } else { "unit" };
            self.code += &format!("theorem t0_{id} : Logic.Tally 0 d{id} {id} := Logic.{leaf}\n");
            if self.optimize && id == 1 {
                self.code += &format!(
                    "theorem b0_1 : Logic.Bound 0 d1 w0 {} 0 := Logic.bottom _ _\n",
                    self.neg
                );
            }
            Stats {
                count: Z::from(id),
                best: (id == 1).then(Z::zero),
                high: false,
            }
        } else {
            let i = n - 1;
            let (l, h, split) = self.children(id, i);
            let low = self.stats(i, l)?;
            let high = self.stats(i, h)?;
            let count = &low.count + &high.count;
            self.code += &format!(
                "theorem t{n}_{id} : Logic.Tally {n} d{id} {count} := @Logic.split {i} d{id} d{l} d{h} {} {} {split} t{i}_{l} t{i}_{h}\n",
                low.count, high.count
            );
            let mut weight = self
                .weights
                .get(self.names.len() - n)
                .cloned()
                .unwrap_or_default();
            if self.neg {
                weight = -weight;
            }
            let right = high.best.as_ref().map(|x| x + &weight);
            let take = limits::choose_high(low.best.as_ref(), right.as_ref());
            let best = if take { right } else { low.best.clone() };
            if let Some(z) = &best
                && self.optimize
            {
                let neg = self.neg;
                let branch = |v: &Option<Z>, d: Id, fallback: Z| match v {
                    Some(c) => (c.clone(), format!("b{i}_{d}")),
                    None => (
                        fallback.clone(),
                        format!("(Logic.impossible {i} w{i} {neg} ({fallback}))"),
                    ),
                };
                let (u, lo) = branch(&low.best, l, z.clone());
                let (v, hi) = branch(&high.best, h, z - &weight);
                self.code += &format!(
                    "theorem b{n}_{id} : Logic.Bound {n} d{id} w{n} {neg} ({z}) := @Logic.bound {i} d{id} d{l} d{h} w{n} {neg} ({z}) ({u}) ({v}) {split} {lo} {hi} (by decide) (by decide)\n"
                );
            }
            Stats {
                count,
                best,
                high: take,
            }
        };
        ensure!(self.cache.len() < BUDGET, DiagramLimit("proof"));
        self.cache.insert((n, id), result.clone());
        Ok(result)
    }

    pub fn solve(&mut self) -> Result<Z> {
        let n = self.names.len();
        if self.optimize {
            self.code += &format!("def w{n} := weights\n");
            for i in (0..n).rev() {
                self.code += &format!("def w{i} := w{}.tail\n", i + 1);
            }
        }
        let root = self.root;
        let s = self.stats(n, root)?;
        self.code += &format!(
            "theorem tally : Logic.Tally {n} rule {} := Eq.mpr (congrArg (fun p => Logic.Tally {n} p {}) reduced) t{n}_{root}\n",
            s.count, s.count
        );
        if let Some(v) = self.violation {
            let c = self.stats(n, v)?.count;
            self.code += &format!(
                "theorem violations : Logic.Tally {n} (Logic.mux rule (Logic.mux assertion d0 d1) d0) {c} := Eq.mpr (congrArg (fun p => Logic.Tally {n} p {c}) bad) t{n}_{v}\n"
            );
        }
        if let Some(best) = s.best {
            let neg = self.neg;
            if self.optimize {
                self.code += &format!(
                    "theorem lower : Logic.Bound {n} rule weights {neg} ({best}) := Eq.mpr (congrArg (fun p => Logic.Bound {n} p weights {neg} ({best})) reduced) b{n}_{root}\n"
                );
            }
        }
        Ok(s.count)
    }

    // Expand only satisfying rows, including both values of skipped bits.
    // The independently checked arithmetic count bounds the table.
    pub fn rows(&self, limit: usize) -> Result<Vec<V>> {
        fn visit(
            d: &Diagram,
            id: Id,
            i: usize,
            bits: &mut V,
            out: &mut Vec<V>,
            limit: usize,
        ) -> Result<()> {
            if id == 0 {
                return Ok(());
            }
            ensure!(out.len() < limit, "too many satisfying rows");
            if i == d.names.len() {
                let layout = d.layout.as_ref().context("missing grid")?;
                out.push(layout.decode(bits));
                return Ok(());
            }
            let (lo, hi, _) = d.children(id, d.names.len() - 1 - i);
            for (v, child) in [(false, lo), (true, hi)] {
                bits[&d.names[i]] = j!(v);
                visit(d, child, i + 1, bits, out, limit)?;
            }
            Ok(())
        }
        let mut rows = vec![];
        visit(self, self.root, 0, &mut j!({}), &mut rows, limit)?;
        Ok(rows)
    }

    pub fn row(&self, mut id: Id, best: bool) -> Option<V> {
        if id == 0 {
            return None;
        }
        let mut row = j!({});
        for (i, name) in self.names.iter().enumerate() {
            let n = self.names.len() - i;
            let (l, h, _) = self.children(id, n - 1);
            let b = if best {
                self.cache[&(n, id)].high
            } else {
                l == 0
            };
            row[name] = j!(b);
            id = if b { h } else { l };
        }
        Some(if let Some(l) = &self.layout {
            l.decode(&row)
        } else {
            row
        })
    }

    // Serialize only reachable nodes in low-before-high postorder.
    pub fn answer(&self) -> V {
        fn visit(d: &Diagram, id: Id, ids: &mut Map<Id, Id>, nodes: &mut Vec<V>) -> Id {
            if let Some(&v) = ids.get(&id) {
                return v;
            }
            let Some(node) = d.node(id) else { return id };
            let l = visit(d, node.low, ids, nodes);
            let h = visit(d, node.high, ids, nodes);
            let k = nodes.len() + 2;
            let i = d.names.len() - 1 - node.bit;
            let name = d
                .layout
                .as_ref()
                .map_or_else(|| j!(d.names[i]), |s| s.labels[i].clone());
            nodes.push(j!([name, l, h]));
            ids.insert(id, k);
            k
        }
        let mut nodes = vec![];
        let root = visit(self, self.root, &mut Map::new(), &mut nodes);
        j!({"root":root,"nodes":nodes})
    }
}
