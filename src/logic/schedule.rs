//! Split a conjunction into connected supports. Keeping the original order
//! within each component preserves the first witness, including cost ties.
use super::*;

pub(super) struct Schedule {
    pub positions: Vec<usize>, // internal position -> public position
    pub bits: Vec<usize>,      // public bit -> internal bit (positions run backwards)
    pub terms: Vec<Id>,
    pub order: Vec<usize>,
}

impl Schedule {
    pub fn new(p: &V, program: &Program) -> Self {
        let n = program.names.len();
        let mut positions = (0..n).collect::<Vec<_>>();
        let mut bits = positions.clone();
        let mut terms = vec![];
        let mut order = vec![];
        if has(p, "booleans") && p["where"][0] == "and" {
            let count = p["where"].as_array().unwrap().len() - 1;
            // Program::connect emits the final right fold consecutively.
            let mut last = program.root;
            for _ in 1..count {
                let Gate::If(x, y, 0) = program.gates[last] else {
                    unreachable!()
                };
                terms.push(x);
                last = y;
            }
            terms.push(last);
            let mut support = Vec::<u128>::new();
            for gate in &program.gates {
                support.push(match *gate {
                    Gate::Bit(i) => 1 << (n - 1 - i),
                    Gate::If(x, y, z) => support[x] | support[y] | support[z],
                    _ => 0,
                });
            }
            // The public "all" format requires a declaration-ordered diagram.
            // A claim can couple otherwise independent constraints.
            if p["ask"] != "all" {
                let mut components: Vec<u128> = vec![];
                for &id in terms.iter().chain(program.claim.iter()) {
                    let mut group = support[id];
                    if group == 0 {
                        continue;
                    }
                    components.retain(|&c| {
                        if c & group == 0 {
                            true
                        } else {
                            group |= c;
                            false
                        }
                    });
                    components.push(group);
                }
                positions.sort_by_key(|&i| {
                    components
                        .iter()
                        .find(|&&c| c & (1 << i) != 0)
                        .map_or(i, |c| c.trailing_zeros() as usize)
                });
                for (i, &j) in positions.iter().enumerate() {
                    bits[n - 1 - j] = n - 1 - i;
                }
            }
            // Fold from the low bits up. Adjacent columns then share the
            // residual diagram of the suffix instead of rebuilding its prefix.
            order.extend(0..count);
            order.sort_by_key(|&k| {
                positions
                    .iter()
                    .position(|&i| support[terms[k]] & (1 << i) != 0)
                    .unwrap_or(n)
            });
            if order.iter().copied().eq(0..count) {
                order.clear();
            }
        }
        Self {
            positions,
            bits,
            terms,
            order,
        }
    }

    pub fn permuted(&self) -> bool {
        !self.positions.iter().copied().eq(0..self.positions.len())
    }

    pub fn declarations(&self) -> String {
        if !self.permuted() {
            return String::new();
        }
        let n = self.positions.len();
        let tuple = |ps: &[usize]| {
            let mut fields: Vec<_> = ps
                .iter()
                .map(|&i| format!("x{}.1", ".2".repeat(i)))
                .collect();
            fields.push("()".into());
            point(fields)
        };
        let mut inverse = vec![0; n];
        for (i, &j) in self.positions.iter().enumerate() {
            inverse[j] = i;
        }
        format!(
            "def coords : Logic.Order {n} := ⟨(fun x => {}), (fun x => {}), (fun _ => rfl), (fun _ => rfl)⟩\n\
            def renameBits := coords.rename\n",
            tuple(&self.positions),
            tuple(&inverse)
        )
    }
}
