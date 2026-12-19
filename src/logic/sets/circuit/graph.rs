//! A path variable records its vertices. A closure records only existence.
use super::*;

impl Compiler<'_> {
    pub(super) fn graph(&mut self, e: &V, depth: usize) -> Result<Table> {
        let g = self.table(e, depth)?;
        ensure!(
            g.shape.1.as_ref() == Some(&g.shape.0),
            "graph requires one vertex universe on both axes"
        );
        Ok(g)
    }

    pub(super) fn paths(&mut self, mut g: Table, depth: usize) -> Result<Table> {
        let n = self.layout.dims(&g.shape).0;
        self.spend(depth, n * n * n)?;
        limits::paths(&mut g.cells, n, 0, 1, |x, y, z| self.mux(x, y, z))?;
        Ok(g)
    }

    pub(super) fn graph_rule(&mut self, op: &str, g: Table, depth: usize) -> Result<Id> {
        let n = self.layout.dims(&g.shape).0;
        let tree_checks = if op == "tree" {
            if n == 0 {
                return Ok(0);
            }
            // An undirected edge occupies two cells. Check symmetry and
            // exclude loops before using the connected n-1 edge criterion.
            let clear = self.clear_diagonal(&g)?;
            let symmetric = self.compare_tables("eq", &g, &self.inverse(&g)?)?;
            let count = self.cardinality(&g.cells, "exactly", &j!(2 * (n - 1)))?;
            Some((clear, symmetric, count))
        } else {
            None
        };
        let r = self.paths(g, depth)?;
        if op == "acyclic" {
            return self.clear_diagonal(&r);
        }
        let mut connected = 1;
        for i in (0..n).rev() {
            let mut row = 1;
            for j in (0..n).rev() {
                if i != j {
                    row = self.mux(r.cells[limits::cell(i, j, n)], row, 0)?;
                }
            }
            connected = self.mux(row, connected, 0)?;
        }
        let Some((clear, symmetric, count)) = tree_checks else {
            return Ok(connected);
        };
        let tree = self.mux(connected, count, 0)?;
        // Keep the same nesting as the independent grid check.
        let valid = self.mux(symmetric, tree, 0)?;
        self.mux(clear, valid, 0)
    }

    fn clear_diagonal(&mut self, g: &Table) -> Result<Id> {
        let n = self.layout.dims(&g.shape).0;
        (0..n).rev().try_fold(1, |rest, i| {
            self.mux(g.cells[limits::cell(i, i, n)], 0, rest)
        })
    }

    pub(super) fn path(&mut self, a: &Table, g: &Table, depth: usize) -> Result<Id> {
        ensure!(
            a.shape.1.as_ref() == Some(&g.shape.0),
            "expected a position-to-vertex relation"
        );
        let (t, n) = self.layout.dims(&a.shape);
        if t == 0 {
            return Ok(0);
        }
        self.spend(depth, t * t + t * n * n)?;
        // A proper coloring of the complete graph on positions is injective.
        let positions = Table {
            shape: Shape(a.shape.0.clone(), Some(a.shape.0.clone())),
            cells: (0..t)
                .flat_map(|i| (0..t).map(move |j| Id::from(i < j)))
                .collect(),
        };
        let distinct = self.function(a, Some(positions), depth)?;
        let at = |i, x| a.cells[limits::cell(i, x, n)];
        let mut edges = 1;
        for i in (0..t - 1).rev() {
            let mut step = 1;
            for x in (0..n).rev() {
                let mut outgoing = 1;
                for y in (0..n).rev() {
                    let edge = g.cells[limits::cell(x, y, n)];
                    let ok = self.mux(at(i + 1, y), edge, 1)?;
                    outgoing = self.mux(ok, outgoing, 0)?;
                }
                let ok = self.mux(at(i, x), outgoing, 1)?;
                step = self.mux(ok, step, 0)?;
            }
            edges = self.mux(step, edges, 0)?;
        }
        self.mux(distinct, edges, 0)
    }
}
