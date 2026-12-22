//! Design the preimage of a pair of step budgets. Every inverse branch
//! is a progression, including the branches that need a finer parameter.
use super::*;
mod generalize;

#[derive(Clone)]
struct Line {
    base: BigUint,
    stride: BigUint,
}

impl Line {
    fn part(&self, m: u32, r: u32) -> Self {
        Self {
            base: &self.base + &self.stride * r,
            stride: &self.stride * m,
        }
    }

    fn emit(&self) -> String {
        format!("⟨{},{}⟩", self.base, self.stride)
    }

    fn pair(&self) -> V {
        j!([self.base.to_string(), self.stride.to_string()])
    }
}

struct Rule {
    index: Line,
    i: u32,
    smaller: Line,
    j: u32,
}

impl Rule {
    fn covers(&self, z: &Line, i: u32, j: u32) -> bool {
        self.i <= i
            && self.j <= j
            && z.stride.is_multiple_of(&self.index.stride)
            && &z.base % &self.index.stride == self.index.base
    }
}

struct Window {
    mul: u32,
    add: u32,
    back: u32,
    fuel: usize,
    rules: Vec<Rule>,
}

impl Window {
    fn branch(&mut self, i: u32, j: u32, x: &Line, y: Line, z: &Line) -> Result<()> {
        self.fuel = self
            .fuel
            .checked_sub(1)
            .context("window exceeds work limit")?;
        if self.rules.iter().any(|r| r.covers(z, i, j)) {
            return Ok(());
        }
        if y.base < x.base && y.stride <= x.stride {
            ensure!(
                !y.base.is_zero() && self.rules.len() < limits::LIST,
                "invalid or oversized rule set"
            );
            self.rules.push(Rule {
                index: z.clone(),
                i,
                smaller: y,
                j,
            });
            return Ok(());
        }
        ensure!(
            y.base >= x.base && y.stride >= x.stride,
            "order changes along this line, refine the input"
        );
        let d = self.back - j;
        if d == 0 {
            return Ok(());
        }
        let gain = BigUint::from(self.mul).pow(d);
        if &gain * &x.base < ((&y.base + 1u32) << d) && &gain * &x.stride <= (&y.stride << d) {
            return Ok(());
        }
        let even = Line {
            base: &y.base << 1,
            stride: &y.stride << 1,
        };
        self.branch(i, j + 1, x, even, z)?;
        let m = limits::inverse_factor(
            self.mul,
            (&y.stride % self.mul).to_u32().context("invalid residue")?,
        );
        for r in 0..m {
            let t = y.part(m, r);
            let twice = t.base << 1usize;
            if &twice % self.mul != self.add.into() {
                continue;
            }
            ensure!(
                twice >= self.add.into(),
                "odd inverse crosses zero, refine the input"
            );
            let odd = Line {
                base: (twice - self.add) / self.mul,
                stride: (t.stride / self.mul) << 1,
            };
            self.branch(i, j + 1, &x.part(m, r), odd, &z.part(m, r))?;
        }
        Ok(())
    }

    fn build(&mut self, x: &Line, steps: u32) -> Result<()> {
        let index = Line {
            base: BigUint::zero(),
            stride: BigUint::one(),
        };
        let mut y = x.clone();
        for i in 0..=steps {
            let odd = i > 0 && y.base.is_odd();
            if i > 0 {
                if odd {
                    y.base = y.base * self.mul + self.add;
                    y.stride *= self.mul;
                }
                y.base >>= 1;
                y.stride >>= 1;
            }
            // An odd predecessor would repeat the previous junction.
            if odd && y.base >= x.base && y.stride >= x.stride {
                if self.back > 0 {
                    self.branch(
                        i,
                        1,
                        x,
                        Line {
                            base: &y.base << 1,
                            stride: &y.stride << 1,
                        },
                        &index,
                    )?;
                }
            } else {
                self.branch(i, 0, x, y.clone(), &index)?;
            }
        }
        // Keep incomparable costs, including those on overlapping lines.
        self.rules.sort_by(|x, y| {
            (x.i, x.j, &x.index.stride, &x.index.base).cmp(&(
                y.i,
                y.j,
                &y.index.stride,
                &y.index.base,
            ))
        });
        for rule in std::mem::take(&mut self.rules) {
            if !self
                .rules
                .iter()
                .any(|r| r.covers(&rule.index, rule.i, rule.j))
            {
                self.rules.push(rule);
            }
        }
        Ok(())
    }
}

fn pair(input: &V) -> Result<(u64, u64)> {
    let [a, b] = array(input)? else {
        bail!("expected a pair")
    };
    Ok((nat(a)?, nat(b)?))
}

// For each affine certificate recover exactly one exponent address.
// Lift one ternary digit per round, with at most three modular tests.
struct Powers {
    initial: u64,
    depth: u32,
}

impl Powers {
    fn line(&self, steps: u64) -> Line {
        let stride = BigUint::from(3u32).pow(self.depth + 1) << steps;
        let base = BigUint::from(2u32).modpow(&self.initial.into(), &stride) - 1u32;
        Line { base, stride }
    }

    fn address(&self, p: &Line, index: &Line) -> Result<(u32, BigUint)> {
        let mut precision = BigUint::one();
        let mut offset = BigUint::zero();
        let mut depth = 0;
        let delta = BigUint::from(3u32).pow(self.depth) * 2u32;
        let target = &p.base + &p.stride * &index.base + 1u32;
        while precision < index.stride {
            let modulus = &p.stride * &precision * 3u32;
            let goal = &target % &modulus;
            let matches = |v: &BigUint| {
                BigUint::from(2u32).modpow(&(&delta * v + self.initial), &modulus) == goal
            };
            for _ in 0..2 {
                if matches(&offset) {
                    break;
                }
                offset += &precision;
            }
            ensure!(matches(&offset), "missing exponent address");
            precision *= 3u32;
            depth += 1;
        }
        ensure!(precision == index.stride, "invalid ternary period");
        Ok((depth, offset))
    }
}

// All periods are powers of three. In increasing order, every later
// progression is either contained in an earlier one or disjoint from it.
fn census(mut rows: Vec<Line>) -> (BigUint, BigUint, Vec<Line>) {
    rows.sort_by(|x, y| x.stride.cmp(&y.stride));
    let period = rows
        .last()
        .map(|x| x.stride.clone())
        .unwrap_or_else(BigUint::one);
    let mut basis: Vec<Line> = vec![];
    let mut count = BigUint::zero();
    for row in rows {
        if basis.iter().any(|b| &row.base % &b.stride == b.base) {
            continue;
        }
        count += &period / &row.stride;
        basis.push(row);
    }
    (period, count, basis)
}

fn terms(basis: &[Line]) -> String {
    basis.iter().map(Line::emit).collect::<Vec<_>>().join(",")
}

pub(super) fn generate(input: &V) -> Result<Design> {
    let (a, b) = pair(&input["window"])?;
    ensure!(a <= 64 && b <= 64, "at most 64 steps per history");
    let wide = has(input, "generalize");
    ensure!(
        !wide || input["generalize"] == true,
        "expected generalize: true"
    );
    let (mul, add, line, powers) = if has(input, "powers") {
        fields(
            input,
            if wide {
                &["powers", "window", "generalize"]
            } else {
                &["powers", "window"]
            },
        )?;
        let (initial, d) = pair(&input["powers"])?;
        ensure!(
            initial % 2 == 0 && a > 0 && a <= initial && d <= 64,
            "expected positive even exponent covering the window and precision at most 64"
        );
        let p = Powers {
            initial,
            depth: d as u32,
        };
        (3, 1, p.line(a), Some(p))
    } else {
        fields(
            input,
            if wide {
                &["map", "line", "window", "generalize"]
            } else {
                &["map", "line", "window"]
            },
        )?;
        let (mul, add) = pair(&input["map"])?;
        let (base, stride) = pair(&input["line"])?;
        ensure!(
            (3..=9).contains(&mul) && mul % 2 == 1 && add < mul && add % 2 == 1,
            "invalid map"
        );
        ensure!(
            base > 0 && stride > 0 && a <= u64::from(stride.trailing_zeros()),
            "expected positive line with stride divisible by 2^steps"
        );
        (
            mul as u32,
            add as u32,
            Line {
                base: base.into(),
                stride: stride.into(),
            },
            None,
        )
    };
    let mut plan = Window {
        mul,
        add,
        back: b as u32,
        fuel: limits::STATES * 8,
        rules: vec![],
    };
    plan.build(&line, a as u32)?;
    let mut rules = vec![];
    let mut terms = vec![];
    let mut addresses = vec![];
    for Rule {
        index,
        i,
        smaller,
        j,
    } in &plan.rules
    {
        let mut rule = j!({"index":index.pair(),"steps":[i,j],"smaller":smaller.pair()});
        let mut term = format!("⟨{},{i},{},{j}⟩", index.emit(), smaller.emit());
        if let Some(p) = &powers {
            let (depth, offset) = p.address(&line, index)?;
            rule["parameter"] = j!([offset.to_string(), index.stride.to_string()]);
            term = format!("⟨{term},{depth},{offset}⟩");
            addresses.push(Line {
                base: offset,
                stride: index.stride.clone(),
            });
        }
        rules.push(rule);
        terms.push(term);
    }
    let book = terms.join(",\n");
    let mut body = format!(
        "open Window\ndef f : Links.Map := ⟨{mul},{add}⟩\ndef p : Links.Line := {}\n",
        line.emit()
    );
    let mut answer = j!({"rules":rules});
    let mut claims;
    if let Some(p) = &powers {
        answer["line"] = line.pair();
        let h = p.initial / 2;
        let d = p.depth;
        body += &format!(
            r#"def addresses : List PowerWindow.Address := [{book}]
def rules := addresses.map PowerWindow.Address.rule
def spec := PowerWindow.solution {h} {d}
def family := PowerWindow.selected addresses
set_option maxHeartbeats 4000000 in
theorem input : PowerWindow.check {h} {d} {a} {b} p addresses := by decide +kernel
theorem lines : Window.check f p {a} {b} rules := (Bool.and_eq_true_iff.mp input).2
theorem classify {{i j : Nat}} (hi : i ≤ {a}) (hj : j ≤ {b}) (t : Nat) :
    spec i j t ↔ family i j t := PowerWindow.exact_at input hi hj t
theorem support : Coverage (spec {a} {b}) (addresses.head?.map PowerWindow.Address.offset) :=
  PowerWindow.support input
theorem extended {{i j : Nat}} (t : Nat) (enough : j ≤ {a}+1)
    (hk : j ≤ PowerWindow.exponent {h} {d} t)
    (cap : 2^(i-j) ≤ 3^(PowerWindow.exponent {h} {d} t-j)) (hj : j ≤ {b}) :
    spec i j t ↔ family (min i {a}) j t := PowerWindow.widen input enough t hk cap hj
"#
        );
        let (period, n, basis) = census(addresses.clone());
        let basis = self::terms(&basis);
        answer["period"] = j!(period.to_string());
        answer["covered"] = j!(n.to_string());
        body += &format!(
            r#"theorem census :
    (Ask.count (fun t => t<{period} ∧ spec {a} {b} t)).valid (some {n}) :=
  PowerWindow.census input [{basis}] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem periodic {{i j : Nat}} (hi : i ≤ {a}) (hj : j ≤ {b}) (t : Nat) :
    spec i j t ↔ spec i j (t%{period}) :=
  PowerWindow.repeats_solution input hi hj (by decide +kernel) t
"#
        );
        claims = vec![
            "input",
            "lines",
            "classify",
            "costs",
            "remainder",
            "reduction",
            "recursive",
            "extended",
            "census",
            "periodic",
        ];
        if wide && a == 2 {
            let m = &period * BigUint::from(3u32).pow(d + 1);
            answer["ordinaryModulus"] = j!(m.to_string());
            body += &format!(
                r#"theorem aligned : Generalize.aligned p rules (4*{m}) := by decide +kernel
theorem ordinary (n t : Nat) (pos : 1<n) (addr : n%{m}=PowerWindow.tower {h} {d} t%{m}) :
    Generalize.meeting f n 2 {b} ↔ n%4≠3 ∨ spec 2 {b} t :=
  Generalize.includeClass input aligned (by decide) n t pos addr
theorem subwindow {{i j : Nat}} (hi : i≤2) (hj : j≤{b}) (n t : Nat) (bits : n%4=3)
    (addr : n%{m}=PowerWindow.tower {h} {d} t%{m}) :
    Generalize.meeting f n i j ↔ spec i j t :=
  Generalize.ordinary input aligned (by decide) hi hj n t bits addr
"#
            );
            claims.extend(["aligned", "ordinary", "subwindow"]);
        }
    } else {
        body += &format!(
            r#"def rules : List Rule := [{book}]
def spec := joint f p
def family := hit rules
set_option maxHeartbeats 4000000 in
theorem lines : Window.check f p {a} {b} rules := by decide +kernel
theorem classify {{i j : Nat}} (hi : i ≤ {a}) (hj : j ≤ {b}) (t : Nat) :
    spec i j t ↔ family i j t := exact_at lines hi hj t
theorem support : Coverage (spec {a} {b}) (rules.head?.map fun r => r.index.base) :=
  Window.support lines
"#
        );
        claims = vec![
            "lines",
            "classify",
            "costs",
            "remainder",
            "reduction",
            "recursive",
        ];
    }
    if wide {
        if powers.is_none() {
            addresses = plan.rules.iter().map(|r| r.index.clone()).collect();
        }
        let (extra, proof) = generalize::extend(&plan, &line, powers.is_some(), addresses)?;
        answer["generalization"] = extra;
        body += &format!("def answerSpec := spec {a} {b}\n{proof}");
        claims.extend([
            "enlarged",
            "generalized",
            "transport",
            "broader",
            "compressed",
            "precision",
            "reindex",
        ]);
    }
    body += &format!(
        r#"def intended := allOf (spec {a} {b})
def answer := family {a} {b}
def question := allOf answer
theorem released : Released intended question question.problem answer :=
  release (classify (Nat.le_refl _) (Nat.le_refl _))
theorem faithful : Faithful intended question question.problem := released.fidelity
theorem coherent : question.problem.coherent := released.coherence
theorem correct : question.problem.valid answer := released.validity
variable {{i j : Nat}} (hi : i ≤ {a}) (hj : j ≤ {b})
include hi hj
theorem costs (t : Nat) : minimal spec i j t ↔ minimal family i j t :=
  frontier (fun u v => classify u v) hi hj t
theorem remainder (D : Nat → Prop) :
    let r := residual D (family i j)
    Released (residual D (spec i j)) r r.problem r.feasible :=
  Window.remaining (classify hi hj)
theorem reduction {{P : Nat → Prop}} (inv : Links.Invariant f P) :
    (∀ n, 0<n → P n) ↔ ∀ n, 0<n → ¬ used p rules i j n → P n :=
  (Window.method inv lines hi hj).reduce
theorem recursive (n : Nat) (pos : 0<n) :
    ∃ z, 0<z ∧ z≤n ∧ ¬ used p rules i j z ∧
      ∃ u ≤ i*(n-z), ∃ v ≤ j*(n-z), f.walk n u=f.walk z v :=
  Window.close lines hi hj n pos"#
    );
    Ok(Design {
        answer,
        body,
        claims,
    })
}
