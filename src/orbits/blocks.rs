use super::*;

// No user text is pasted into a Lean identifier or an expression.
pub(super) fn discover(input: &V) -> Result<Proof> {
    let (m, c) = (nat(&input["mul"])?, nat(&input["add"])?);
    ensure!(
        [m, c].iter().all(|i| i % 2 == 1 && *i <= 255),
        "expected odd coefficients in 1..255"
    );
    let mut source = format!(
        "open Links Block Ranking\nset_option maxRecDepth 8192\nset_option maxHeartbeats 2000000\ndef f : Links.Map := ⟨{m},{c}⟩\n"
    );
    let mut names = vec![];
    let mut answer = j!({});
    let mut discovery = String::new();
    let pattern = if has(input, "word") {
        if has(input, "at") {
            fields(input, &["mul", "add", "word", "at"])?;
        } else {
            fields(input, &["mul", "add", "word"])?;
        }
        string(&input["word"])?.to_owned()
    } else {
        fields(input, &["mul", "add", "seed", "budget"])?;
        let (seed, budget) = (nat(&input["seed"])?, nat(&input["budget"])?);
        ensure!(
            seed > 0 && (1..=128).contains(&budget),
            "expected positive seed and budget 1..128"
        );
        let mut x = BigUint::from(seed);
        let mut seen = Map::new();
        let mut walk = String::new();
        let mut one = None;
        let mut stem = None;
        for i in 0..=budget {
            if let Some(s) = seen.insert(x.clone(), i) {
                stem = Some(s);
                break;
            }
            if x.is_one() {
                one = Some(i);
            }
            if x.is_odd() {
                walk.push('O');
                x = x * m + c;
            } else {
                walk.push('E');
            }
            x >>= 1;
        }
        let Some(s) = stem else {
            // A finite failure to find a cycle is explicitly horizon-limited.
            let count = budget + 1;
            source += &format!(
                r#"theorem distinct : ((List.range {count}).map (f.walk {seed})).Nodup := by decide +kernel
def reference := Orbit.decision (Orbit.separate f {seed} {count})
def question := Orbit.decision (((List.range {count}).map (f.walk {seed})).Nodup)
theorem faithful : Faithful reference question question.problem := Orbit.window _ _ _
theorem coherent : question.problem.coherent := Orbit.decide_coherent _
theorem correct : question.problem.valid true := iff_of_true rfl distinct
theorem released : Released reference question question.problem true :=
  ⟨faithful,coherent,correct⟩
"#
            );
            let answer = j!({"distinct_prefix":count});
            return Ok(Proof::new(answer, source, &["distinct"]));
        };
        let w = walk.split_off(s as usize);
        let d = w.len();
        source += &format!(
            r#"theorem visit : f.walk {seed} {s} = {x} := by decide +kernel
theorem lap : f.walk {seed} ({s}+{d}) = f.walk {seed} {s} := by decide +kernel
theorem allVisits (i : Nat) : ∃ j < {s}+{d}, f.walk {seed} i = f.walk {seed} j :=
  Block.covers (by decide) lap i
"#
        );
        discovery = format!(
            "theorem follows : matchesWord f (f.walk {seed} {s}) w ∧ w.length={d} := by decide +kernel\n"
        );
        names.extend(["follows", "visit", "lap", "allVisits", "outcome"]);
        if let Some(t) = one {
            source += &format!("theorem outcome : f.walk {seed} {t} = 1 := by decide +kernel\n");
        } else {
            source += &format!(
                "theorem outcome : ∀ i, f.walk {seed} i ≠ 1 :=\n  avoids (by decide) lap (by decide +kernel)\n"
            );
        }
        answer = j!({"stem":s,"loop_entry":x.to_string(),"visit_one":one});
        w
    };
    ensure!(
        (1..=128).contains(&pattern.len()) && pattern.bytes().all(|b| matches!(b, b'O' | b'E')),
        "expected 1..128 letters E or O"
    );
    let w = pattern.bytes().map(|b| b == b'O').collect::<Vec<_>>();
    let (mut a, mut b, mut d) = (BigUint::one(), BigUint::zero(), BigUint::one());
    for &odd in &w {
        if odd {
            a *= m;
            b = b * m + &d * c;
        }
        d <<= 1;
    }
    source += &format!(
        r#"def w : List Bool := {w:?}
theorem computed : form f w = ⟨{a},{b},{d}⟩ := by decide +kernel
theorem strict : Strict (relation f w) (fun x => defect (form f w) x ≠ 0)
    (fun x => rank (defect (form f w) x)) := ranked (by decide) (by decide +kernel)
theorem repeated (x k : Nat) (h : copies f w x k) :
    {d}^k * defect (form f w) (f.walk x (k*w.length)) = {a}^k * defect (form f w) x :=
  by
    have e := accelerate (by decide) h
    rw [computed] at e ⊢
    exact e
theorem limit (x k : Nat) : copies f w x k ↔
    defect (form f w) x = 0 ∨ k*w.length ≤ rank (defect (form f w) x) :=
  capacity (by decide) x k
"#
    );
    source += &discovery;
    names.extend(["computed", "strict", "repeated", "limit", "exact"]);
    let rhs = if d > a && !b.is_zero() && b.is_multiple_of(&(&d - &a)) {
        let start = &b / (&d - &a);
        let mut x = start.clone();
        let valid = w.iter().all(|&odd| {
            if x.is_odd() != odd {
                return false;
            }
            if odd {
                x = x.clone() * m + c;
            }
            x >>= 1;
            true
        });
        ensure!(valid && x == start, "fixed candidate failed parity replay");
        answer["repeats_forever"] = j!([start.to_string()]);
        format!("x = {start}")
    } else {
        answer["repeats_forever"] = j!([]);
        "False".into()
    };
    source += &format!(
        r#"theorem exact (x : Nat) (pos : 0 < x) :
    Infinite (relation f w) x ↔ {rhs} := by
  rw [realized (by decide) (by decide +kernel),forever (by decide) (by decide +kernel),computed]
  change ({a}*x + {b} = {d}*x ∧ matchesWord f x w) ↔ {rhs}
"#
    );
    if rhs == "False" {
        source += "  constructor\n  · rintro ⟨eq,_⟩;omega\n  · intro h;contradiction\n";
    } else {
        source += "  constructor\n  · intro h;omega\n  · intro h;subst x;decide +kernel\n";
    }
    if has(input, "at") {
        let digits = string(&input["at"])?;
        ensure!(
            !digits.is_empty()
                && digits.len() <= 4096
                && !digits.starts_with('0')
                && digits.bytes().all(|v| v.is_ascii_digit()),
            "expected 1..4096 decimal digits of a positive start"
        );
        let x = digits.parse::<BigUint>()?;
        let left = &a * &x + &b;
        let right = &d * &x;
        let gap = if left >= right {
            left - right
        } else {
            right - left
        };
        names.push("atStart");
        if let Some(t) = gap.trailing_zeros() {
            let u = gap >> t;
            let len = w.len();
            let copies = t / (len as u64);
            source += &format!(
                r#"set_option exponentiation.threshold 16384
theorem atStart (k : Nat) : copies f w {x} k ↔ k ≤ {copies} := by
  obtain ⟨nz,v⟩ := valuation_exact (n:=defect (form f w) {x}) (d:={t}) (u:={u})
    (by decide +kernel) (by decide +kernel)
  rw [limit,v,show w.length={len} by decide +kernel]
  omega
"#
            );
            answer["max_copies"] = j!(copies);
        } else {
            source += &format!(
                r#"theorem atStart (k : Nat) : copies f w {x} k :=
  (limit _ _).mpr (.inl (by decide +kernel))
"#
            );
            answer["max_copies"] = j!("infinite");
        }
    }
    source += &format!(
        r#"def reference := Orbit.starts (fun n => ∀ k, copies f w n k)
def question := Orbit.starts (Infinite (relation f w))
def solution (x : Nat) := 0 < x ∧ {rhs}
theorem faithful : Faithful reference question question.problem :=
  Orbit.pattern (f:=f) (w:=w) (by decide) (by decide +kernel)
theorem coherent : question.problem.coherent := True.intro
theorem correct : question.problem.valid solution := by
  intro x
  exact ⟨fun ⟨p,h⟩ => ⟨p,(Synthesized.exact x p).mpr h⟩,
    fun ⟨p,h⟩ => ⟨p,(Synthesized.exact x p).mp h⟩⟩
theorem released : Released reference question question.problem solution :=
  ⟨faithful,coherent,correct⟩
"#
    );
    answer["word"] = j!(pattern);
    answer["affine"] = j!([a.to_string(), b.to_string(), d.to_string()]);
    Ok(Proof::new(answer, source, &names))
}
