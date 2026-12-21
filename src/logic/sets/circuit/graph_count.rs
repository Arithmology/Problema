//! Count a graph once by choosing a single coordinate per unordered pair.
//! This representation is only for counts. No labels or isomorphisms are removed.
use super::*;
use crate::manifest::{Space, sum};

// The v1 finite model admits at most 256 constraints.
const CHECKS: usize = 256;

fn edge(i: usize, j: usize) -> String {
    format!("e{}v{}", i.min(j), i.max(j))
}

// Fix the smallest vertex first, and retain one of the two directions.
// A simple cycle is directed exactly when its signed sum has magnitude
// equal to its length. Loops and antiparallel pairs are absent by construction.
fn cycles(path: &mut Vec<usize>, n: usize, out: &mut Vec<String>) -> Option<()> {
    let k = path.len();
    if k >= 3 && path[1] < path[k - 1] {
        if out.len() == CHECKS {
            return None;
        }
        let mut terms = String::new();
        for (&a, &b) in path.iter().zip(path.iter().cycle().skip(1)) {
            if a > b {
                terms.push('-');
            } else if !terms.is_empty() {
                terms.push('+');
            }
            terms.push_str(&edge(a, b));
        }
        out.push(format!("({terms})^2<{}", k * k));
    }
    for i in path[0] + 1..n {
        if !path.contains(&i) {
            path.push(i);
            cycles(path, n, out)?;
            path.pop();
        }
    }
    Some(())
}

impl Layout {
    pub(super) fn graph_count(&self, slot: &Slot, rules: &[&V]) -> Option<Space> {
        let var = j!(["var", slot.name]);
        let tree = rules.iter().any(|e| e[0] == "tree" && e[1] == var);
        let target = if tree { "tree" } else { "acyclic" };
        if !rules.iter().any(|e| e[0] == target && e[1] == var) {
            return None;
        }
        let (n, _) = self.dims(&slot.shape);
        // Keep the explicit cut/cycle expansion inside the finite grammar.
        if n < 2 || (tree && 1usize.checked_shl((n - 1) as u32)? > CHECKS) {
            return None;
        }
        let mut s = Space::default();
        let mut edges = vec![];
        for i in 0..n {
            for j in i + 1..n {
                s.range(&edge(i, j), if tree { 0 } else { -1 }, 1);
                edges.push((i, j));
            }
        }
        if tree {
            // Connectivity and n-1 edges characterize a tree.
            s.tests.push(format!(
                "{}={}",
                sum(edges.iter().map(|&(i, j)| edge(i, j)).collect()),
                n - 1
            ));
            for mask in 1..1usize << (n - 1) {
                let crossing = edges
                    .iter()
                    .filter(|&&(i, j)| ((mask >> i) ^ (mask >> j)) & 1 != 0);
                s.tests.push(format!(
                    "{}>=1",
                    sum(crossing.map(|&(i, j)| edge(i, j)).collect())
                ));
            }
        } else {
            for i in 0..n {
                cycles(&mut vec![i], n, &mut s.tests)?;
            }
        }
        for e in rules {
            if e[0] == target && e[1] == var {
                continue;
            }
            let (op, [row, k]) = op(e).ok()? else {
                return None;
            };
            if row[0] != "row" || row[1] != var {
                return None;
            }
            let i = self.at(&slot.shape.0, &row[2]).ok()?;
            if op == "atmost" && k.as_u64()? >= (n - 1) as u64 {
                continue;
            }
            let cmp = match op {
                "atmost" => "<=",
                "atleast" => ">=",
                "exactly" => "=",
                _ => return None,
            };
            let degree = sum((0..n)
                .filter(|&j| j != i)
                .map(|j| {
                    let name = edge(i, j);
                    if tree {
                        name
                    } else if i < j {
                        format!("max(0,{name})")
                    } else {
                        format!("max(0,-{name})")
                    }
                })
                .collect());
            s.tests.push(format!("{degree}{cmp}{k}"));
        }
        (s.tests.len() <= CHECKS).then_some(s)
    }
}
