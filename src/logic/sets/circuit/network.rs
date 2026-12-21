//! An arc has a stable name even when its endpoints coincide with another arc.
use super::*;

pub(super) struct Network<'a> {
    edges: &'a str,
    pub(super) vertices: &'a str,
    pub(super) arcs: Vec<(usize, usize)>,
}

impl Layout {
    pub(super) fn network<'a>(&self, spec: &'a V) -> Result<Network<'a>> {
        let ("arcs", [es, vs, pairs @ ..]) = op(spec)? else {
            bail!("expected named arcs")
        };
        let (edges, vertices) = (string(es)?, string(vs)?);
        let es = self.universes.get(edges).context("unknown arc universe")?;
        ensure!(
            self.universes.contains_key(vertices),
            "unknown vertex universe"
        );
        ensure!(
            es.len() == pairs.len(),
            "expected one endpoint pair per arc"
        );
        let arcs = collect(pairs.iter().map(|p| {
            let ("pair", [x, y]) = op(p)? else {
                bail!("expected endpoints")
            };
            Ok((self.at(vertices, x)?, self.at(vertices, y)?))
        }))?;
        Ok(Network {
            edges,
            vertices,
            arcs,
        })
    }
}

impl Compiler<'_> {
    fn separates(&mut self, side: &Table, s: usize, t: usize) -> Result<Id> {
        let outside = self.mux(side.cells[t], 0, 1)?;
        self.mux(side.cells[s], outside, 0)
    }

    pub(super) fn cut(&mut self, side: &Table, s: &V, t: &V) -> Result<Id> {
        ensure!(side.shape.1.is_none(), "a cut requires a vertex set");
        let v = &side.shape.0;
        self.separates(side, self.layout.at(v, s)?, self.layout.at(v, t)?)
    }

    pub(super) fn crossing(&mut self, side: &Table, spec: &V) -> Result<Table> {
        let a = self.layout.network(spec)?;
        ensure!(
            side.shape.1.is_none() && side.shape.0 == a.vertices,
            "wrong vertex set for cut"
        );
        let cells = collect(a.arcs.iter().map(|&(s, t)| self.separates(side, s, t)))?;
        Ok(Table {
            shape: Shape(a.edges.to_owned(), None),
            cells,
        })
    }

    fn partial_map(&mut self, r: &Table) -> Result<Id> {
        let (n, k) = self.layout.dims(&r.shape);
        let mut ok = 1;
        for i in (0..n).rev() {
            let row = self.cardinality(&r.cells[i * k..(i + 1) * k], "atmost", &j!(1))?;
            ok = self.mux(row, ok, 0)?;
        }
        Ok(ok)
    }

    pub(super) fn matching(&mut self, r: &Table) -> Result<Id> {
        let cols = self.inverse(r)?;
        let rows = self.partial_map(r)?;
        let cols = self.partial_map(&cols)?;
        self.mux(rows, cols, 0)
    }

    pub(super) fn flow(
        &mut self,
        f: &Table,
        spec: &V,
        source: &V,
        sink: &V,
        q: Option<&V>,
        depth: usize,
    ) -> Result<Id> {
        let a = self.layout.network(spec)?;
        ensure!(f.shape.0 == a.edges, "flow rows must use the arc universe");
        let (s, t) = (
            self.layout.at(a.vertices, source)?,
            self.layout.at(a.vertices, sink)?,
        );
        if let Some(q) = q {
            integer(q)?;
        }
        if s == t {
            return Ok(0);
        }
        let (m, k) = self.layout.dims(&f.shape);
        let n = self.layout.universes[a.vertices].len();
        self.spend(depth, n * m + m * k)?;
        let units = |e: usize| &f.cells[e * k..(e + 1) * k];
        let mut canonical = 1;
        for e in (0..m).rev() {
            let mut state = (1, 1);
            for &b in units(e).iter().rev() {
                state = limits::prepend_unit(b, state, 0, |x, y, z| self.mux(x, y, z))?;
            }
            canonical = self.mux(state.1, canonical, 0)?;
        }
        // The sum of net flows is zero. The sink follows from the other rows.
        let mut valid = 1;
        for v in (0..n).rev() {
            if v == t {
                continue;
            }
            let mut bits = vec![];
            for (e, &(x, _)) in a.arcs.iter().enumerate() {
                if x == v {
                    bits.extend_from_slice(units(e));
                }
            }
            let out = bits.len();
            for (e, &(_, y)) in a.arcs.iter().enumerate() {
                if y == v {
                    for &b in units(e) {
                        bits.push(self.mux(b, 0, 1)?);
                    }
                }
            }
            let zero = j!(0);
            let target = if v == s { q } else { Some(&zero) };
            let mut ok = self.counted(
                &bits,
                if target.is_some() {
                    "exactly"
                } else {
                    "atleast"
                },
                target.unwrap_or(&zero),
                Some(bits.len() - out),
            )?;
            if v == s
                && let Some(d) = q
            {
                let nonnegative = self.program.guard(&j!(["le", 0, d]), "le", &zero, d)?;
                ok = self.mux(nonnegative, ok, 0)?;
            }
            valid = self.mux(ok, valid, 0)?;
        }
        self.mux(canonical, valid, 0)
    }
}
