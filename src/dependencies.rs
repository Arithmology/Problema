//! Discover affine families of strictly smaller premises. Rust searches
//! backwards from a shared endpoint. Lean verifies the forward paths and
//! can additionally exclude every alternative on each remaining line.
use super::*;

#[derive(Clone, Copy, Debug)]
struct Line {
    base: u128,
    stride: u128,
}

#[derive(Clone, Copy)]
struct Map {
    mul: u128,
    add: u128,
}

struct Search {
    map: Map,
    split: u128,
    fuel: usize,
    rules: Vec<V>,
    witnesses: Vec<String>,
    pending: Vec<u128>,
}

impl Search {
    // At most 30 forward and 30 inverse steps. Even allowing 9n+9,
    // a line starting below 2^30+2 stays below (2^30+5)*9^30 after
    // both phases. None of the intermediate doublings exceed u128.
    fn endpoint(&self, mut line: Line, steps: u32) -> Line {
        for _ in 0..steps {
            debug_assert_eq!(line.stride % 2, 0);
            if line.base % 2 == 1 {
                line.base = line.base * self.map.mul + self.map.add;
                line.stride *= self.map.mul;
            }
            line.base /= 2;
            line.stride /= 2;
        }
        line
    }

    fn inverse(&mut self, source: Line, y: Line, j: u32) -> Result<Option<(Line, u32)>> {
        self.fuel = self
            .fuel
            .checked_sub(1)
            .context("inverse search exhausted, reduce depth")?;
        if y.base < source.base && y.stride <= source.stride {
            return Ok(Some((y, j)));
        }
        // Every possible premise has positive stride divisible by 2^j.
        if (2u128 << j) > source.stride {
            return Ok(None);
        }
        let Map { mul, add } = self.map;
        // Even a string of inverse odd steps cannot shrink this stride enough.
        // Compare via a right shift so the left side never overflows.
        let remaining = source.stride.ilog2() - j;
        let best = if mul == 1 {
            source.stride
        } else {
            (source.stride * mul.pow(remaining)) >> remaining
        };
        if y.stride > best {
            return Ok(None);
        }
        if 2 * y.base > add
            && (2 * y.base - add).is_multiple_of(mul)
            && y.stride.is_multiple_of(mul)
        {
            let odd = Line {
                base: (2 * y.base - add) / mul,
                stride: 2 * (y.stride / mul),
            };
            if let Some(hit) = self.inverse(source, odd, j + 1)? {
                return Ok(Some(hit));
            }
        }
        self.inverse(
            source,
            Line {
                base: 2 * y.base,
                stride: 2 * y.stride,
            },
            j + 1,
        )
    }

    fn discover(&mut self, line: Line, depth: u32) -> Result<String> {
        let Line { base: b, stride: w } = line;
        let steps = w.trailing_zeros();
        let end = self.endpoint(line, steps);
        if let Some((Line { base: x, stride: y }, back)) = self.inverse(line, end, 0)? {
            self.rules.push(j!({"base":b,"stride":w,"steps":steps,
                "smaller_base":x,"smaller_stride":y,"smaller_steps":back}));
            let proof = format!("⟨⟨{b},{w}⟩,{steps},⟨{x},{y}⟩,{back}⟩");
            let leaf = format!("(.via {proof})");
            self.witnesses.push(proof);
            return Ok(leaf);
        }
        if depth == 0 {
            self.pending.push(b);
            return Ok(format!("(.keep {b})"));
        }
        let split = self.split;
        let mut tree = String::from(if split == 2 { "(.two" } else { "(.three" });
        for i in 0..split {
            let child = Line {
                base: b + i * w,
                stride: w * split,
            };
            tree.push(' ');
            tree.push_str(&self.discover(child, depth - 1)?);
        }
        tree.push(')');
        Ok(tree)
    }
}

pub(crate) fn propose(input: &V) -> Result<(V, String, Vec<String>)> {
    let mut keys = vec!["mul", "add", "base", "stride", "split", "depth"];
    let exhaustive = if has(input, "exhaustive") {
        keys.push("exhaustive");
        input["exhaustive"]
            .as_bool()
            .context("expected a Boolean")?
    } else {
        false
    };
    fields(input, &keys)?;
    let number = |k: &str| {
        input[k]
            .as_u64()
            .map(u128::from)
            .with_context(|| format!("expected natural {k}"))
    };
    let (a, c, b, w, split, d) = (
        number("mul")?,
        number("add")?,
        number("base")?,
        number("stride")?,
        number("split")?,
        number("depth")?,
    );
    ensure!(
        [a, c].iter().all(|v| *v <= 9 && *v % 2 == 1),
        "odd coefficients in 1..=9 required"
    );
    ensure!(
        w > 0 && (2..2 + w).contains(&b),
        "expected least representative above one"
    );
    ensure!(
        matches!(split, 2 | 3) && d <= 12,
        "unsupported branching or depth"
    );
    let total = split.pow(d as u32);
    let s = w * total;
    ensure!(
        s <= 1 << 30 && total <= limits::STATES as u128,
        "partition too large"
    );
    let mut solver = Search {
        map: Map { mul: a, add: c },
        split,
        fuel: 2_000_000,
        rules: vec![],
        witnesses: vec![],
        pending: vec![],
    };
    let tree = solver.discover(Line { base: b, stride: w }, d as u32)?;
    let pending = &solver.pending;
    let left = pending.len();
    let reduced = total - left as u128;
    let rules = solver.rules.len();
    let book = solver.witnesses.join(",\n");
    let is_collatz = a == 3 && c == 1;
    let deadline = s.trailing_zeros();
    let example = (1u128 << deadline) * 3 - 1;
    let mut answer = j!({"period":s,"total":total,"reduced":reduced,"remaining":left,
        "rules":solver.rules,"pending":pending});
    ensure!(
        answer.to_string().len() < limits::BYTES,
        "too many rules, reduce depth"
    );
    let mut names = vec!["checked", "catalogue", "counts", "minimal", "invariants"];
    let mut source = format!(
        r#"{}open Problema.Links
namespace Discovered
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def plan : Tree := {tree}
theorem checked : Report ⟨{a},{c}⟩ {b} {w} {s} plan :=
  report (by decide) (by decide) (by rfl)
theorem catalogue : plan.book = [{book}] ∧ plan.todo = {pending:?} := ⟨rfl,rfl⟩
theorem counts : plan.book.length = {rules} ∧ plan.todo.Nodup ∧ plan.todo.length = {left} ∧
    {w} * {split}^{d} = {s} ∧ {split}^{d} = {total} ∧ {reduced} + {left} = {total} ∧
    (plan.book.map (fun a => {s} / a.source.stride)).sum = {reduced} :=
  ⟨rfl,checked.partition.unique,rfl,rfl,rfl,rfl,rfl⟩
theorem minimal (keep : Nat → Prop) :
    (∀ n, (2 ≤ n ∧ n%{w} = {b}%{w}) → keep n ∨ Used plan.book n) ↔
      ∀ n, Pending {s} plan.todo n → keep n := checked.minimal keep
theorem invariants (P : Nat → Prop) (h : Invariant ⟨{a},{c}⟩ P) :
    (∀ n, 0 < n → P n) ↔
      ∀ n, 0 < n → (¬ (2 ≤ n ∧ n%{w} = {b}%{w}) ∨ Pending {s} plan.todo n) → P n :=
  checked.reduce h
"#,
        replay::HEADER
    );
    if is_collatz {
        names.extend(["collatz", "obstruction"]);
        answer["obstruction"] = j!({"window":deadline,"start":example});
        source += &format!(
            r#"theorem collatz : (∀ n, 0 < n → ∃ i, Collatz.orbit n i = 1) ↔
    ∀ n, 0 < n → (¬ (2 ≤ n ∧ n%{w} = {b}%{w}) ∨ Pending {s} plan.todo n) → Reaches n :=
  checked.collatz_iff
theorem obstruction : ¬ Shortcut Links.collatz {deadline} {example} :=
  delayed _ _ (by decide)
"#
        );
    }
    if exhaustive {
        let bound = s.ilog2();
        names.push("irreducible");
        answer["excluded"] = j!(left);
        source += &format!(
            r#"theorem irreducible : ∀ n ∈ plan.todo, Coverage (fun z : Link =>
    z.source = ⟨n,{s}⟩ ∧ 0 < z.smaller.stride ∧ z.check ⟨{a},{c}⟩) none :=
  Links.irreducible (d := {deadline}) (j := {bound}) rfl rfl
    (by decide) (by decide) (by decide) (by rfl)
"#
        );
    }
    source += "end Discovered\n";
    Ok((
        answer,
        source,
        names
            .into_iter()
            .map(|n| format!("Discovered.{n}"))
            .collect(),
    ))
}

/// Rebuild the problem and its answer from typed integers, then check every
/// proof before accepting either a new report or an external submission.
pub fn certify(input: &V, expected: Option<&V>, emit: Option<&Path>) -> Result<V> {
    external(input)?;
    let (answer, source, names) = propose(input)?;
    if let Some(v) = expected {
        fields(v, &["problem", "answer", "provenance"])?;
        ensure!(
            v["problem"] == *input && v["answer"] == answer,
            "dependency report mismatch"
        );
    }
    let report = j!({"problem":input,"answer":answer,"provenance":replay::check(&source,&names)?});
    ensure!(
        report.to_string().len() < limits::BYTES,
        "dependency certificate exceeds wire limit"
    );
    if let Some(v) = expected {
        ensure!(v == &report, "dependency provenance mismatch")
    }
    if let Some(path) = emit {
        write_new(path, &source)?
    }
    Ok(report)
}

/// Replay the parent before deriving child specifications. No class can
/// disappear because a later child exceeds the discovery or proof budget.
pub fn followups(input: &V, parent: &V, depth: u32) -> Result<Vec<V>> {
    ensure!((1..=12).contains(&depth), "invalid follow-up depth");
    let report = certify(input, Some(parent), None)?;
    let period = report["answer"]["period"]
        .as_u64()
        .context("invalid period")?;
    let split = input["split"].as_u64().context("invalid split")?;
    let size = split.pow(depth);
    ensure!(
        size <= limits::STATES as u64 && period * size <= 1 << 30,
        "follow-up too large"
    );
    Ok(array(&report["answer"]["pending"])?
        .iter()
        .map(|base| {
            let mut child = input.clone();
            child["base"] = base.clone();
            child["stride"] = j!(period);
            child["depth"] = j!(depth);
            child
        })
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::{example, reject_lean};

    fn fixed(v: &V) -> u64 {
        v.as_u64().unwrap()
    }

    // Walk the original numbers. Check that the proof does not silently
    // change the starting progression, merge point or covered population.
    fn inspect(q: &V) -> Result<V> {
        let (r, _, _) = propose(q)?;
        let p = fixed(&r["period"]);
        let stride = fixed(&q["stride"]);
        let start = fixed(&q["base"]);
        let walk = |mut n: u64, len: u64| {
            for _ in 0..len {
                if n % 2 == 1 {
                    n = fixed(&q["mul"]) * n + fixed(&q["add"]);
                }
                n /= 2;
            }
            n
        };
        let mut found = Set::new();
        for row in array(&r["rules"])? {
            let b = fixed(&row["base"]);
            let w = fixed(&row["stride"]);
            assert!((2..2 + w).contains(&b));
            assert_eq!(p % w, 0);
            for k in 0..(p / w) * 3 {
                let x = b + w * k;
                let y = fixed(&row["smaller_base"]) + fixed(&row["smaller_stride"]) * k;
                assert!((1..x).contains(&y));
                assert_eq!(
                    walk(x, fixed(&row["steps"])),
                    walk(y, fixed(&row["smaller_steps"]))
                );
                assert!(found.insert(x));
            }
        }
        assert_eq!(found.len() as u64, 3 * fixed(&r["reduced"]));
        for n in array(&r["pending"])? {
            for k in 0..3 {
                assert!(found.insert(fixed(n) + k * p));
            }
        }
        assert_eq!(
            found,
            (0..3 * (p / stride)).map(|k| start + k * stride).collect()
        );
        Ok(r)
    }

    #[test]
    fn different_maps_and_both_radices() -> Result<()> {
        for mul in (1..=9).step_by(2) {
            for add in (1..=9).step_by(2) {
                for split in [2, 3] {
                    inspect(
                        &j!({"mul":mul,"add":add,"stride":1,"base":2,"depth":5,"split":split}),
                    )?;
                }
            }
        }
        let other = inspect(&example("dependencies/other"))?;
        assert!(array(&other["pending"])?.contains(&j!(5)));
        let names = [
            "Control.least",
            "Control.preserves",
            "Control.self",
            "Control.combined",
            "Control.limit",
            "Control.stronger",
            "Control.simultaneous",
        ]
        .map(str::to_owned);
        replay::check(include_str!("../tests/Dependencies.lean"), &names)?;
        Ok(())
    }

    #[test]
    fn twenty_steps_against_the_entire_period() -> Result<()> {
        let mut q = example("dependencies/binary");
        let p = inspect(&q)?;
        assert_eq!(p["remaining"], 144);
        let mut todo = Set::new();
        q["stride"] = p["period"].clone();
        q["depth"] = j!(8);
        for b in array(&p["pending"])? {
            q["base"] = b.clone();
            let page = inspect(&q)?;
            for v in array(&page["pending"])? {
                assert!(todo.insert(fixed(v)));
            }
        }
        assert_eq!(todo.len(), 15870);
        let mut survivors = 0;
        for n in 2..2 + (1 << 20) {
            let mut x = n;
            for _ in 0..20 {
                if x % 2 == 1 {
                    x = 3 * x + 1;
                }
                x /= 2;
                if x < n {
                    break;
                }
            }
            if x >= n {
                survivors += 1;
            } else {
                assert!(!todo.contains(&n))
            }
        }
        assert_eq!(survivors, 27328);
        let sieve = inspect(&example("dependencies/ternary"))?;
        assert_eq!(sieve["remaining"], 1174);
        assert_eq!(array(&sieve["rules"])?.len(), 13);
        Ok(())
    }

    #[test]
    fn boundaries_and_budget() -> Result<()> {
        let mut q = example("dependencies/binary");
        for (k, v) in [
            ("mul", 0),
            ("mul", 2),
            ("add", 11),
            ("base", 3),
            ("stride", 0),
            ("depth", 13),
            ("split", 4),
            ("split", 3),
            ("extra", 1),
            ("exhaustive", 1),
        ] {
            let mut bad = q.clone();
            bad[k] = j!(v);
            assert!(propose(&bad).is_err());
        }
        q["stride"] = j!(u64::MAX);
        assert!(propose(&q).is_err());
        let mut s = Search {
            map: Map { mul: 9, add: 9 },
            split: 2,
            fuel: 0,
            rules: vec![],
            witnesses: vec![],
            pending: vec![],
        };
        let line = Line {
            base: 1 << 30,
            stride: 1 << 30,
        };
        assert!(s.discover(line, 0).is_err());
        for v in [line.base - 1, line.base + 1] {
            let end = s.endpoint(Line { base: v, ..line }, 30);
            assert!(end.base.checked_mul(1 << 30).is_some());
        }
        Ok(())
    }

    #[test]
    fn reject_altered_rules_claims_and_receipts() -> Result<()> {
        let q = example("dependencies/fifteen");
        let v = certify(&q, None, None)?;
        assert_eq!(v["answer"]["rules"][0]["smaller_base"], 13);
        for key in [
            "base",
            "stride",
            "steps",
            "smaller_base",
            "smaller_stride",
            "smaller_steps",
        ] {
            let mut forged = v.clone();
            forged["answer"]["rules"][0][key] = j!(0);
            assert!(certify(&q, Some(&forged), None).is_err());
        }
        let mut forged = v.clone();
        forged["provenance"]["axioms"]["Discovered.checked"] = j!([]);
        assert!(certify(&q, Some(&forged), None).is_err());
        let (_, src, _) = propose(&q)?;
        let law = src
            .strip_prefix(replay::HEADER)
            .unwrap()
            .split("theorem catalogue")
            .next()
            .unwrap();
        for fake in [
            "⟨15,64⟩,6,⟨15,64⟩,6",
            "⟨15,64⟩,6,⟨13,52⟩,1",
            "⟨14,64⟩,6,⟨13,54⟩,1",
        ] {
            let changed = law.replace("⟨15,64⟩,6,⟨13,54⟩,1", fake);
            assert_ne!(law, changed);
            reject_lean(&changed, &["Discovered.checked".into()]);
        }
        // There is a shortcut for 15. A fabricated absence certificate fails.
        reject_lean(
            "open Problema.Links\ntheorem falseExclusion :
          absent collatz ⟨15,64⟩ 6 (travel collatz 6 ⟨15,64⟩) = true := by rfl",
            &["falseExclusion".into()],
        );
        Ok(())
    }
}
