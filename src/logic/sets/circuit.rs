use super::*;
mod declaration;
mod graph;
mod graph_count;
mod network;

struct Table {
    shape: Shape,
    cells: Vec<Id>,
}

struct Compiler<'a> {
    layout: &'a Layout,
    program: Program,
    work: usize,
}

impl Layout {
    fn compiler(&self) -> Compiler<'_> {
        let names = (0..self.labels.len()).map(|i| format!("m{i}")).collect();
        let mut gates = vec![Gate::Literal(false), Gate::Literal(true)];
        gates.extend((0..self.labels.len()).rev().map(Gate::Bit));
        Compiler {
            layout: self,
            program: Program {
                names,
                gates,
                root: 0,
                claim: None,
                violation: None,
            },
            work: 0,
        }
    }

    pub fn shape(&self, e: &V) -> Result<Shape> {
        Ok(self.compiler().table(e, 1)?.shape)
    }

    pub(in crate::logic) fn program(&self, p: &V) -> Result<Program> {
        let mut c = self.compiler();
        c.program.root = c.rule(&p["where"], 1)?;
        if let Some(claim) = p.get("claim") {
            let q = c.rule(claim, 1)?;
            c.program.claim = Some(q);
            let bad = c.mux(q, 0, 1)?;
            c.program.violation = Some(c.mux(c.program.root, bad, 0)?);
        }
        Ok(c.program)
    }
}

impl Compiler<'_> {
    fn spend(&mut self, depth: usize, cells: usize) -> Result<()> {
        self.work += cells;
        ensure!(
            depth <= 20 && self.work <= 65536,
            "set expression exceeds work limit"
        );
        Ok(())
    }
    fn mux(&mut self, x: Id, y: Id, z: Id) -> Result<Id> {
        ensure!(self.program.gates.len() < 8192, "set circuit too large");
        Ok(match x {
            0 => z,
            1 => y,
            _ => self.program.push(Gate::If(x, y, z)),
        })
    }
    fn any(&mut self, xs: &[Id]) -> Result<Id> {
        xs.iter().rev().try_fold(0, |acc, &x| self.mux(x, 1, acc))
    }
    fn table(&mut self, e: &V, depth: usize) -> Result<Table> {
        self.spend(depth, 1)?;
        let d = depth + 1;
        let l = self.layout;
        let (op, args) = op(e)?;
        let table = match (op, args) {
            ("var", [name]) => {
                let v = l.var(name)?;
                Table {
                    shape: v.shape.clone(),
                    cells: (v.offset + 2..v.offset + 2 + v.len).collect(),
                }
            }
            ("full" | "empty" | "set" | "relation", _) => {
                let arity = match op {
                    "set" => 1,
                    "relation" => 2,
                    _ => args.len(),
                };
                ensure!(args.len() >= arity, "missing universe");
                let shape = l.axes(&args[..arity])?;
                let (m, n) = l.dims(&shape);
                ensure!(m * n <= 4096, "literal table too large");
                let mut cells = vec![Id::from(op == "full"); m * n];
                for v in &args[arity..] {
                    let entry = if arity == 1 {
                        std::slice::from_ref(v)
                    } else {
                        let ("pair", xy) = wire::op(v)? else {
                            bail!("expected an ordered pair")
                        };
                        xy
                    };
                    let (i, j) = l.position(&shape, entry)?;
                    ensure!(
                        cells[limits::cell(i, j, n)] == 0,
                        "duplicate literal member"
                    );
                    cells[limits::cell(i, j, n)] = 1;
                }
                Table { shape, cells }
            }
            ("union" | "intersection" | "difference", [a, b]) => {
                let (a, b) = (self.table(a, d)?, self.table(b, d)?);
                ensure!(a.shape == b.shape, "different universes");
                let mut cells = vec![];
                for (x, y) in a.cells.into_iter().zip(b.cells) {
                    cells.push(match op {
                        "union" => self.mux(x, 1, y)?,
                        "intersection" => self.mux(x, y, 0)?,
                        _ => {
                            let no = self.mux(y, 0, 1)?;
                            self.mux(x, no, 0)?
                        }
                    });
                }
                Table {
                    shape: a.shape,
                    cells,
                }
            }
            ("complement", [a]) => {
                let a = self.table(a, d)?;
                Table {
                    shape: a.shape,
                    cells: collect(a.cells.into_iter().map(|x| self.mux(x, 0, 1)))?,
                }
            }
            ("product", [a, b]) => {
                let (a, b) = (self.table(a, d)?, self.table(b, d)?);
                ensure!(
                    a.shape.1.is_none() && b.shape.1.is_none(),
                    "product expects unary sets"
                );
                let mut cells = vec![];
                for x in a.cells {
                    for &y in &b.cells {
                        cells.push(self.mux(x, y, 0)?);
                    }
                }
                Table {
                    shape: Shape(a.shape.0, Some(b.shape.0)),
                    cells,
                }
            }
            ("inverse", [a]) => {
                let a = self.table(a, d)?;
                self.inverse(&a)?
            }
            ("crossing", [side, arcs]) => {
                let side = self.table(side, d)?;
                self.crossing(&side, arcs)?
            }
            ("paths", [g]) => {
                let g = self.graph(g, d)?;
                self.paths(g, depth)?
            }
            ("row", [a, x]) => {
                let a = self.table(a, d)?;
                let i = l.at(&a.shape.0, x)?;
                let n = l.dims(&a.shape).1;
                Table {
                    shape: Shape(a.shape.1.context("row expects a relation")?, None),
                    cells: a.cells[i * n..(i + 1) * n].to_vec(),
                }
            }
            ("project", [a]) => {
                let a = self.table(a, d)?;
                ensure!(a.shape.1.is_some(), "projection expects a relation");
                let (m, n) = l.dims(&a.shape);
                let cells = collect((0..m).map(|i| self.any(&a.cells[i * n..(i + 1) * n])))?;
                Table {
                    shape: Shape(a.shape.0, None),
                    cells,
                }
            }
            ("compose", [a, b]) => {
                let (a, b) = (self.table(a, d)?, self.table(b, d)?);
                ensure!(
                    a.shape.1.as_ref() == Some(&b.shape.0) && b.shape.1.is_some(),
                    "composition requires matching middle universes"
                );
                let (m, n) = l.dims(&a.shape);
                let k = l.dims(&b.shape).1;
                self.spend(depth, m * n * k)?;
                let mut cells = vec![];
                for i in 0..m {
                    for j in 0..k {
                        let paths = collect((0..n).map(|h| {
                            self.mux(
                                a.cells[limits::cell(i, h, n)],
                                b.cells[limits::cell(h, j, k)],
                                0,
                            )
                        }))?;
                        cells.push(self.any(&paths)?);
                    }
                }
                Table {
                    shape: Shape(a.shape.0, b.shape.1),
                    cells,
                }
            }
            _ => bail!("invalid set or relation"),
        };
        self.spend(depth, table.cells.len())?;
        Ok(table)
    }

    fn inverse(&self, a: &Table) -> Result<Table> {
        let (m, n) = self.layout.dims(&a.shape);
        let mut cells = vec![];
        for j in 0..n {
            for i in 0..m {
                cells.push(a.cells[limits::cell(i, j, n)]);
            }
        }
        Ok(Table {
            shape: Shape(
                a.shape.1.clone().context("inverse expects a relation")?,
                Some(a.shape.0.clone()),
            ),
            cells,
        })
    }

    fn compare_tables(&mut self, name: &str, a: &Table, b: &Table) -> Result<Id> {
        ensure!(a.shape == b.shape, "different universes");
        let (m, n) = self.layout.dims(&a.shape);
        let mut out = 1;
        for i in (0..m).rev() {
            let mut line = 1;
            for j in (0..n).rev() {
                let (x, y) = (
                    a.cells[limits::cell(i, j, n)],
                    b.cells[limits::cell(i, j, n)],
                );
                let test = match name {
                    "subset" => self.mux(x, y, 1)?,
                    "disjoint" => {
                        let no = self.mux(y, 0, 1)?;
                        self.mux(x, no, 1)?
                    }
                    _ => {
                        let no = self.mux(y, 0, 1)?;
                        self.mux(x, y, no)?
                    }
                };
                line = self.mux(test, line, 0)?;
            }
            out = self.mux(line, out, 0)?;
        }
        if name == "ne" {
            self.mux(out, 0, 1)
        } else {
            Ok(out)
        }
    }

    fn cardinality(&mut self, xs: &[Id], name: &str, k: &V) -> Result<Id> {
        self.counted(xs, name, k, None)
    }

    fn counted(&mut self, xs: &[Id], name: &str, k: &V, incoming: Option<usize>) -> Result<Id> {
        integer(k)?;
        let n = xs.len();
        self.spend(0, n * n)?;
        let mut next = vec![];
        for j in 0..=n {
            let sym = match name {
                "atleast" => "≥",
                "atmost" => "≤",
                _ => "=",
            };
            let guard = match incoming {
                Some(offset) => {
                    let target = if name == "atleast" {
                        "none".to_owned()
                    } else {
                        format!("(some {})", number(k)?)
                    };
                    format!("Network.accepts {target} (Int.ofNat {j} - Int.ofNat {offset})")
                }
                None => format!("decide (({j} : Int) {sym} {})", number(k)?),
            };
            let answer = if index(k).is_some() {
                None
            } else {
                let b = int(k)? + Z::from(incoming.unwrap_or(0));
                Some(match name {
                    "atleast" => Z::from(j) >= b,
                    "atmost" => Z::from(j) <= b,
                    _ => Z::from(j) == b,
                })
            };
            next.push(self.program.push(Gate::Guard(guard, answer)));
        }
        for (i, &x) in xs.iter().enumerate().rev() {
            for j in 0..=i {
                next[j] = self.mux(x, next[j + 1], next[j])?;
            }
        }
        Ok(next[0])
    }

    // A total function is a coloring without edge constraints. Process one
    // vertex and its outgoing edges at a time, keeping both suffix states.
    fn function(&mut self, a: &Table, graph: Option<Table>, depth: usize) -> Result<Id> {
        ensure!(a.shape.1.is_some(), "expected a vertex-to-color relation");
        let (v, k) = self.layout.dims(&a.shape);
        if let Some(g) = &graph {
            ensure!(
                g.shape.0 == a.shape.0 && g.shape.1.as_ref() == Some(&a.shape.0),
                "edge axes must match the vertex universe"
            );
            self.spend(depth, v * v * k)?;
        }
        let row = |i: usize| &a.cells[i * k..(i + 1) * k];
        let mut result = 1;
        for i in (0..v).rev() {
            let mut suffix = (1, 0);
            for &bit in row(i).iter().rev() {
                suffix = limits::prepend_choice(bit, suffix, 0, |x, y, z| self.mux(x, y, z))?;
            }
            let mut valid = suffix.1;
            if let Some(g) = &graph {
                let mut adjacent = 1;
                for j in (0..v).rev() {
                    let edge = g.cells[limits::cell(i, j, v)];
                    if edge == 0 {
                        continue;
                    }
                    let mut apart = 1;
                    for (&x, &y) in row(i).iter().zip(row(j)).rev() {
                        let no = self.mux(y, 0, 1)?;
                        let ok = self.mux(x, no, 1)?;
                        apart = self.mux(ok, apart, 0)?;
                    }
                    let ok = self.mux(edge, apart, 1)?;
                    adjacent = self.mux(ok, adjacent, 0)?;
                }
                valid = self.mux(valid, adjacent, 0)?;
            }
            result = self.mux(valid, result, 0)?;
        }
        Ok(result)
    }

    // Each position chooses one symbol. Constrain one column at a time
    // against that domain so the diagram never counts labeled copies.
    fn arrange(&mut self, a: &Table, counts: &[V], depth: usize) -> Result<Id> {
        ensure!(
            a.shape.1.is_some(),
            "expected a position-to-symbol relation"
        );
        let (n, k) = self.layout.dims(&a.shape);
        ensure!(counts.len() == k, "expected one count per symbol");
        for quota in counts {
            integer(quota)?;
        }
        // Every position contributes once, so the sum and the other
        // columns determine column zero. Keep the sum symbolic in families.
        let balance = if counts.iter().any(|q| index(q).is_some()) {
            let terms = collect(counts.iter().map(number))?.join(",");
            let test = format!("decide (([{terms}] : List Int).sum = ({n} : Int))");
            self.program.push(Gate::Guard(test, None))
        } else if collect(counts.iter().map(int))?.into_iter().sum::<Z>() == Z::from(n) {
            1
        } else {
            return Ok(0);
        };
        let mut result = self.function(a, None, depth)?;
        for (c, quota) in counts.iter().enumerate().skip(1).rev() {
            let column: Vec<_> = (0..n).map(|i| a.cells[limits::cell(i, c, k)]).collect();
            let test = self.cardinality(&column, "exactly", quota)?;
            result = self.mux(test, result, 0)?;
        }
        self.mux(balance, result, 0)
    }

    fn rule(&mut self, e: &V, depth: usize) -> Result<Id> {
        self.spend(depth, 1)?;
        if let Some(b) = e.as_bool() {
            return Ok(Id::from(b));
        }
        let (name, args) = op(e)?;
        let d = depth + 1;
        let l = self.layout;
        match (name, args) {
            ("function", [a]) | ("coloring", [a, _]) => {
                let a = self.table(a, d)?;
                let graph = args.get(1).map(|g| self.table(g, d)).transpose()?;
                self.function(&a, graph, depth)
            }
            ("flow", [f, a, s, t] | [f, a, s, t, _]) => {
                let f = self.table(f, d)?;
                self.flow(&f, a, s, t, args.get(4), depth)
            }
            ("cut", [side, s, t]) => {
                let side = self.table(side, d)?;
                self.cut(&side, s, t)
            }
            ("matching", [r]) => {
                let r = self.table(r, d)?;
                self.matching(&r)
            }
            ("tree" | "connected" | "acyclic", [g]) => {
                let g = self.graph(g, d)?;
                self.graph_rule(name, g, depth)
            }
            ("path", [a, g]) => {
                let a = self.table(a, d)?;
                let g = self.graph(g, d)?;
                self.path(&a, &g, depth)
            }
            ("permutation", [a]) => {
                let a = self.table(a, d)?;
                self.arrange(&a, &vec![j!(1); l.dims(&a.shape).1], depth)
            }
            ("arrange", [a, counts @ ..]) => {
                let a = self.table(a, d)?;
                self.arrange(&a, counts, depth)
            }
            ("member", [a, rest @ ..]) => {
                let a = self.table(a, d)?;
                let (i, j) = l.position(&a.shape, rest)?;
                Ok(a.cells[limits::cell(i, j, l.dims(&a.shape).1)])
            }
            ("exactly" | "atleast" | "atmost", [a, k]) => {
                let a = self.table(a, d)?;
                self.cardinality(&a.cells, name, k)
            }
            ("eq" | "ne" | "subset" | "disjoint", [a, b]) => {
                let (a, b) = (self.table(a, d)?, self.table(b, d)?);
                self.compare_tables(name, &a, &b)
            }
            ("le" | "ge" | "lt" | "gt", [a, b]) => self.program.guard(e, name, a, b),
            ("not" | "and" | "or" | "implies" | "if" | "iff" | "xor", _) => {
                let ids = collect(args.iter().map(|x| self.rule(x, d)))?;
                self.program.connect(name, ids)
            }
            _ => bail!("invalid set constraint"),
        }
    }
}
