use super::*;
use generate::propose;
use std::fs;

pub(crate) fn example(name: &str) -> V {
    read(format!("examples/{name}.json")).unwrap()
}

pub(crate) fn certify(problems: Vec<V>) -> Result<Vec<V>> {
    let mut results = vec![];
    for chunk in problems.chunks(limits::BATCH) {
        let pairs = collect(chunk.iter().map(|p| {
            assert_eq!(language::parse(&language::render(p)?)?, *p);
            Ok((p.clone(), propose(p)?))
        }))?;
        for out in verify::batch(pairs, Check::default())? {
            let b = out.certificate;
            let evidence = &b["provenance"]["axioms"];
            if has(&b, "refutation") {
                fields(
                    evidence,
                    &["coverage", "faithful", "stated", "refuted", "refused"],
                )?;
            } else {
                fields(
                    evidence,
                    &[
                        "coverage", "faithful", "stated", "coherent", "correct", "released",
                    ],
                )?;
                let mut deps = Set::new();
                for k in ["coverage", "faithful", "stated", "coherent", "correct"] {
                    deps.extend(
                        array(&evidence[k])?
                            .iter()
                            .map(string)
                            .collect::<Result<Vec<_>>>()?,
                    );
                }
                assert_eq!(evidence["released"], j!(deps));
            }
            results.push(b);
        }
    }
    Ok(results)
}

#[test]
fn replay_public_library_and_foundations() -> Result<()> {
    let mut names = vec![];
    for file in fs::read_dir("Problema")? {
        let path = file?.path();
        if path.extension().is_none_or(|x| x != "lean") {
            continue;
        }
        let mut scope = vec![];
        let text = fs::read_to_string(path)?;
        for line in text.lines() {
            let name = || line.split_whitespace().nth(1).unwrap();
            if line.starts_with("namespace ") {
                scope.push(name());
            }
            if line.starts_with("end ") {
                scope.pop().unwrap();
            }
            if line.starts_with("theorem ") {
                names.push(format!("{}.{}", scope.join("."), name()));
            }
        }
        assert!(scope.is_empty());
    }
    names.sort();
    assert_eq!(names.len(), 1837);
    let r = replay::independent("Problema", &names, None)?;
    let deps = obj(&r["axioms"])?;
    let mut foundation = j!({});
    let mut all = Set::new();
    for (name, d) in deps {
        all.extend(collect(array(d)?.iter().map(string))?);
        if let Some(k) = name.strip_prefix("Problema.Foundation.") {
            foundation[k] = d.clone();
        }
    }
    assert_eq!(
        foundation,
        j!({
            "propext_iff":[],"quotient_iff":[],"encode_decode":[],"decode_encode":[],
            "lean_propext":["propext"],"lean_quotient":["Quot.sound"],"lean_choice":["Classical.choice"]
        })
    );
    assert_eq!(
        all,
        Set::from(["Classical.choice", "Quot.sound", "propext"])
    );
    let policy = read("nanoda.json")?;
    assert_eq!(
        collect(array(&policy["permitted_axioms"])?.iter().map(string))?
            .into_iter()
            .collect::<Set<_>>(),
        all
    );
    assert_eq!(policy["unpermitted_axiom_hard_error"], true);
    assert_eq!(
        r["lean"]["version"],
        include_str!("../lean-toolchain")
            .trim()
            .split(":v")
            .last()
            .unwrap()
    );
    let hash = std::process::Command::new("lean")
        .arg("--githash")
        .output()?;
    assert_eq!(
        r["lean"]["githash"],
        std::str::from_utf8(&hash.stdout)?.trim()
    );
    Ok(())
}

#[test]
fn replay_hardness_examples() -> Result<()> {
    // Pin the conclusions separately from the example's proof terms.
    let source = concat!(
        "import Problema.Standard\n",
        include_str!("../examples/Hardness.lean"),
        r#"
open Problema Problema.Standard Hardness Hardness.Rotation Hardness.Cases
#guard (Squares.run (15,2)).answers.one.value.isNone
#guard (Squares.run (15,2)).answers.unique.value.isNone
#guard (Squares.run (15,2)).answers.prove.value.isSome
#guard (Squares.run (15,2)).answers.count.value == some (some 0)
#guard (Squares.run (16,2)).answers.one.value.isSome
#guard (Squares.run (16,2)).answers.unique.value.isNone
#guard (Squares.run (16,2)).answers.count.value == some (some 2)
#guard (Squares.run (0,2)).answers.one.value == some 0
#guard (Squares.run (0,2)).answers.unique.value == some 0
#guard (Squares.run (0,2)).answers.count.value == some (some 1)
theorem controls : (Ask.one (square 16)).coherent ∧ ¬ (Ask.one (square 16)).valid 3 ∧
    ¬ Step lhs rhs :=
  ⟨⟨4,rfl⟩,show (3 : Int) * 3 ≠ 16 by decide,fun h => absurd ((moves_iff _ _).mpr h) (by decide)⟩
theorem rotationCheck : word lhs = letters ∧ word rhs = letters ∧ Exact (Chain lhs rhs) List.length 4 ∧
    (∀ x y, word x = letters → word y = letters → ∃ xs, Chain x y xs ∧ xs.length ≤ 4) ∧
    (∀ t, t ∈ refs → ∃ xs, Chain base t xs ∧ ∀ ys, Chain lhs rhs ys → xs.length < ys.length) :=
  ⟨rfl,rfl,four,diameter.coherence,Rotation.strict⟩
theorem boundaries : Profile (full 0) 1 0 ∧ Profile (full 1) 2 1 ∧
    Profile (full 2) 4 2 ∧ Profile (full 3) 8 3 :=
  ⟨maximum 0,maximum 1,maximum 2,maximum 3⟩
theorem choiceCheck : Profile together 2 1 ∧ Profile guarded 4 2 ∧
    (∀ i, Certified (Ask.count (without i)) (some 2)) ∧
    (∀ n, Coverage (Models (full n)) none ∧ Profile (full n) (2^n) n) :=
  ⟨contrast.1,contrast.2.1,deletion,fun n => ⟨(maximal n).1,maximum n⟩⟩

open Hardness.Cases.Words
theorem wordCheck (d : Nat) :
    (∀ a i, full d a i ↔ a = bits d i) ∧
    request d intended = ⟨_,Ask.one (Models (full d))⟩ ∧
    request d counting = ⟨_,Ask.count (Models (full d))⟩ ∧
    (∀ a : Bits d → Bool, Exact (checks a) Tree.depth d) ∧
    (∀ i : Labels d, Certified (Ask.optimize
      (fun ds : List (Labels d) => ∃ a, accepts (· ∉ ds) a) (fun ds => ds.length)) [i]) ∧
    Exact (identifies (n := d)) List.length (2^d) ∧
    Coverage (forces intended (fun r => Models (rule d r))) none :=
  ⟨full_iff,(meaning d).2.1,(meaning d).2.2,reads,oneDeletion,whole d,blind d⟩
theorem readingCheck : Exact Formula.equality (fun f => f.literals.length) 4 ∧
    Exact (forces intended localAnswer) List.length 4 ∧
    Certified (selectWidth false) 8 ∧ Certified (selectWidth true) 2 ∧
    Profile (full 8) 256 8 ∧ ¬ eligible false 9 := by
  refine ⟨Formula.four,localTests,selections.1,selections.2,maximum 8,fun h => ?_⟩
  obtain ⟨t,ok,le⟩ := h.2.2.1 (fun _ => false)
  exact (by decide : ¬ 9 ≤ 8) (Nat.le_trans ((reads _).bound ok) le)

open Hardness.Cases.Words.Discovery
theorem discoveryCheck (d k q : Nat) (i : Labels d) :
    Exact (fun t : Tree (Labels d) Bool => ∀ a,
      t.run a = true ↔ accepts (fun j => a j = false) (bits d i)) Tree.depth 1 ∧
    ((∃ ts : List (Tree (Labels d) (Labels d)), ts.length ≤ k ∧
      ∀ a, (∃ j, a j = true) → ∃ t ∈ ts, readsUsed a t ≤ q ∧ a (t.run a) = true)
      ↔ 2^d ≤ k * (q+1)) :=
  ⟨Discovery.verify i,possible_iff d k q⟩

theorem hintCheck :
    Exact (possible 0 1) id 0 ∧ Exact (possible 100 1) id (2^100-1) ∧
    Exact (possible 100 (2^96)) id 15 ∧ Exact (possible 100 (2^100)) id 0 ∧
    ¬ possible 3 0 8 ∧ ¬ possible 3 3 1 ∧ possible 3 3 2 :=
  ⟨hints 0 0,hints 0 100,hints 96 4,hints 100 0,by simp only [possible_iff]; decide⟩

-- The same tree may stop early, repeat a query or return a wrong answer.
theorem runCheck :
    let t : Tree Bool Bool := .ask false (.ask false (.leaf true) (.leaf false)) (.leaf false)
    Finds 1 t (fun _ => true) ∧ ¬ Finds 1 t id ∧ Finds 2 t id ∧
    ¬ Finds 2 t (fun _ => false) ∧ ¬ Finds 0 (.leaf false) id := by
  simp [Finds,readsUsed,Tree.run]

open Hardness.Cases.Verification
theorem verificationCheck (d k q : Nat) :
    ((∃ ts : List (Tree (Labels d) Bool), ts.length ≤ k ∧
      (∀ t ∈ ts, t.depth ≤ q) ∧ ∀ a, (Ask.one (accepts (fun i => a i = false))).coherent ↔
        ∃ t ∈ ts, t.run a = true) ↔ 2^d ≤ k * q) ∧
    Exact (Checkable (fun a : Labels d → Bool =>
      Coverage (accepts (fun i => a i = false)) none)) id (2^d) := by
  constructor
  · simpa only [Bounded,Verifies,allowed] using someWord d k q
  · have eq : (fun a : Labels d → Bool => Coverage (accepts (fun i => a i = false)) none) =
        (fun a => ¬ ∃ i, a i = true) := funext fun a => propext (not_congr (allowed a))
    rw [eq]
    exact noWord d

theorem messageCheck :
    let p := fun d (a : Labels d → Bool) => ∃ i, a i = true
    ¬ Bounded (p 0) 1 0 ∧ Bounded (p 0) 1 1 ∧ ¬ Bounded (p 3) 0 8 ∧
    ¬ Bounded (p 100) (2^96) 15 ∧ Bounded (p 100) (2^96) 16 ∧
    ¬ Verifies (p 0) (· ∈ [.leaf true, .ask () (.leaf false) (.leaf true)]) 1 := by
  dsimp only
  simp only [someWord]
  refine ⟨by decide,by decide,by decide,by decide,by decide,fun h => ?_⟩
  have bad := (h.2 (fun _ => false)).mpr ⟨.leaf true,by simp,rfl⟩
  simp at bad

theorem switchCheck (d : Nat) :
    let verify := fun a b => Checkable (fun v => (ReadOnce.switches a d).2.eval v = b)
    Exact (verify true true) id (2^d) ∧ Exact (verify false true) id (2^d) ∧
    Exact (verify true false) id (5^d) ∧ Exact (verify false false) id (3^d) :=
  ⟨ReadOnce.separation true true d, ReadOnce.separation false true d,
    ReadOnce.separation true false d, ReadOnce.separation false false d⟩

#guard Collatz.run 127 6 == 1457
theorem descentCheck (m window cutoff : Nat) (color : Nat → Fin m) (rank : Nat → Nat)
    (mono : ∀ x y, cutoff ≤ x → x ≤ y → color x = color y → rank x ≤ rank y) (start : Nat) :
    ∃ n ≥ start, ∀ i ≤ window, rank n ≤ rank (Collatz.run n i) := by
  apply Classical.byContradiction
  intro no
  apply Descent.blocked m window (max start cutoff) color
  refine ⟨rank,fun x y hx => mono x y (by omega),fun n hn => ?_⟩
  apply Classical.byContradiction
  intro miss
  exact no ⟨n,by omega,fun i hi => Nat.le_of_not_gt fun lt => miss ⟨i,hi,lt⟩⟩

-- Without symmetry, observing 01 leaves 10 undetermined.
def directed (cmp : Bool → Bool → Bool) : Probe → Prop
  | .same b => cmp b b
  | .mixed => cmp false true
  | .count => False
theorem observationLimits :
    Exact (forces () (fun _ _ : Unit => True)) List.length 0 ∧
    Coverage (forces (fun a b => a == b) directed) none := by
  refine ⟨minimum ⟨[],fun _ _ => rfl,rfl⟩ (fun _ _ => Nat.zero_le _),?_⟩
  rintro ⟨qs,h⟩
  have e := h (fun x y => (x == y) || x) (by
    rintro (b|_|_) _ <;> try rfl
    cases b <;> rfl)
  exact Bool.false_ne_true (congrFun (congrFun e true) false).symm
"#
    );
    let targets = [
        "boundaries",
        "controls",
        "rotationCheck",
        "choiceCheck",
        "wordCheck",
        "readingCheck",
        "discoveryCheck",
        "hintCheck",
        "runCheck",
        "verificationCheck",
        "messageCheck",
        "switchCheck",
        "Hardness.Cases.Verification.checkable_iff",
        "Hardness.Cases.Verification.Bounded.refute",
        "descentCheck",
        "Hardness.Cases.Words.Discovery.finds_iff",
        "Hardness.Cases.Words.Discovery.missed",
        "Hardness.Cases.Words.Discovery.hints",
        "observationLimits",
        "Hardness.Cases.Words.probes_iff",
        "Hardness.exact_iff",
        "Hardness.Rotation.catalog",
        "Hardness.Rotation.reverse_chain",
        "Hardness.Rotation.Step.preserves",
        "Hardness.Rotation.work",
        "Hardness.Rotation.rounds",
        "Hardness.Rotation.noGain",
        "Hardness.Cases.feasible",
        "Hardness.Cases.sound",
        "Hardness.Cases.strict",
        "Hardness.Cases.maximal",
        "Hardness.Cases.emptyList",
        "Hardness.Cases.lateValid",
        "Hardness.Cases.wrongLabel",
    ];
    replay::check(source, &targets.map(String::from))?;
    Ok(())
}

#[test]
fn replay_progress_examples() -> Result<()> {
    // Use the actual exhaustive certificate, including its checked pending list.
    let (_, generated, _) = dependencies::propose(&example("dependencies/exhaustive"))?;
    let mut source = String::from(concat!(
        "import Problema\n",
        include_str!("../examples/Progress.lean")
    ));
    source.push_str(generated.strip_prefix("import Problema\n").unwrap());
    source.push_str(
        r#"
open Progress Progress.Direction ProgressExample
theorem savingCheck (work : Nat → Costs) :
    let xs := Discovered.plan.todo
    Saves (separate xs work) (single xs work) 14 ∧
    ∀ n, separate xs work n → ∃ m, single xs work m ∧ 16 * (m-1) ≤ n := by
  have count : Discovered.plan.todo.length = 16 := Discovered.counts.2.2.1
  exact ⟨saving count work,fun _ h => factor (by decide) work h⟩

theorem submissionCheck (work : Nat → Costs)
    (ok : ∀ i ∈ Discovered.plan.todo, ∀ k, work i k → resolves i 8)
    (n) (done : single Discovered.plan.todo work n) :
    Certified (Ask.prove (∀ m, 0 < m → ∃ j, Collatz.orbit m j = 1)) () :=
  release (by decide) ok done

theorem sharpCheck : ¬ Saves (separate Discovered.plan.todo (fun _ => exactly 0))
    (single Discovered.plan.todo (fun _ => exactly 0)) 15 := by
  intro h
  have cheap : separate Discovered.plan.todo (fun _ => exactly 0) 16 :=
    ⟨fun _ => 0,fun _ _ => rfl,rfl⟩
  obtain ⟨_,⟨_,_,_,_,rfl⟩,le⟩ := h _ cheap
  omega

theorem rangeCheck : guarantee old new = 3 ∧ guarantee new old = -5 ∧
    (¬ ∀ rest, Saves (Via (fun i => exactly (old i)) rest)
      (Via (fun i => exactly (new i)) rest) 4) := by
  rw [guarantee_iff (fun _ => minimum _) (fun _ => minimum _)]
  decide

-- A common zero-cost bypass defeats the three-unit guarantee.
theorem bypassCheck :
    ¬ ∀ rest, Saves (Via (fun i => fun n => n = old i ∨ n = 0) rest)
      (Via (fun i => fun n => n = new i ∨ n = 0) rest) 3 := by
  intro h
  obtain ⟨_,_,le⟩ := robust_iff.mp h 0 0 (.inr rfl)
  omega

theorem emptyCheck : Coverage (Via (fun i => exactly (old i)) (fun _ _ => False)) none := by
  rintro ⟨_,_,_,_,_,h,_⟩
  exact h

theorem timeCheck (t b : Nat) :
    Distance (fun k => Collatz.run (1024*t+227) k = 1) (b+6) ↔
      Distance (fun k => Collatz.run (16*t+3) k = 1) b :=
  shift (six t).1 (six t).2

theorem discoveryCheck :
    score prices (tests 0) = 3 ∧ score prices (tests 1) = 1 ∧ score prices (tests 2) = 4 ∧
    choose prices tests = 1 ∧ respond prices (tests 0) false = 2 ∧
    respond prices (tests 1) false = 0 ∧ respond prices (tests 1) true = 1 ∧
    risk prices (tests 1) (fun b => if b then 0 else 1) = 20 := by decide +kernel
"#,
    );
    let targets = [
        "savingCheck",
        "submissionCheck",
        "sharpCheck",
        "rangeCheck",
        "bypassCheck",
        "emptyCheck",
        "timeCheck",
        "discoveryCheck",
        "ProgressExample.bounds",
        "ProgressExample.sufficient",
    ];
    replay::check(&source, &targets.map(String::from))?;
    Ok(())
}

#[test]
fn replay_impossibility_examples() -> Result<()> {
    let source = concat!(
        include_str!("../examples/Impossibility.lean"),
        r#"
open Problema Impossibility
theorem repairCheck : Coverage (fits (fun _ => True)) none ∧
    (∀ keep, Coverage (fits keep) none ↔ ∀ i, keep i) ∧
    (∀ i, Certified (Ask.optimize deletes (fun w => w.1.length)) ([i],repair i)) ∧
    (∀ i, balanced (repair i) ∧ ∀ j, distance (repair i) j = if j = i then 12 else 16) ∧
    (∀ i, changeCost (repair i) = 4 ∧
      Certified (Ask.optimize balanced (fun t => changeCost t)) (repair i)) :=
  ⟨impossible,essential,oneDeletion,repaired,fourUnits⟩
theorem tableCheck :
    (∀ keep i, fits keep (repair i) ↔ ¬ keep i) ∧
    Certified (Ask.optimize identifies (fun ts => ts.length)) ((List.finRange 10).map repair) ∧
    ¬ identifies (([0,1,2,3,4,5,6,7,8,8] : List Pair).map repair) :=
  ⟨observes,tenTests,fun h => (by decide : (9 : Pair) ∉ [0,1,2,3,4,5,6,7,8,8])
    ((test_iff _).mp h 9)⟩
"#
    );
    replay::check(
        source,
        &[
            "repairCheck".into(),
            "tableCheck".into(),
            "Impossibility.allPairs".into(),
        ],
    )?;
    Ok(())
}

#[test]
fn external_kernel_rejects_an_extra_axiom() {
    let source =
        "axiom extra : False\nnamespace Case0\ntheorem forged : False := extra\nend Case0\n";
    let err = replay::check(source, &["Case0.forged".into()])
        .unwrap_err()
        .to_string();
    assert!(
        err.to_lowercase().contains("axiom") && err.contains("nanoda"),
        "{err}"
    );
}

// Every rejected input from the frozen reference. Where a counterexample reached
// Lean, require a proof failure, so an unavailable executable cannot pass the test.
fn attempt(case: &V) -> Result<()> {
    let a = &case["input"];
    let opt = |v: &V| if v.is_null() { None } else { Some(v.clone()) };
    match string(&case["op"])? {
        "input" => {
            language::render(a)?;
        }
        "parse" => {
            language::parse(string(a)?)?;
        }
        "generate" => {
            propose(a)?;
        }
        "expand" => {
            family::expand(a)?;
        }
        "symbolic" => {
            family::prove(&a[0], opt(&a[1]).as_ref(), None)?;
        }
        "compare" => {
            compare(&a[0], &a[1], None)?;
        }
        "cover" => {
            audit(&a[0], opt(&a[1]).as_ref(), a[2] == true, None)?;
        }
        "check" => {
            let pairs = serde_json::from_value(a[0].clone())?;
            verify::batch(
                pairs,
                Check {
                    only: string(&a[1])?.parse()?,
                    require_coverage: a[2] == true,
                    emit: None,
                },
            )?;
        }
        _ => panic!("unknown fixture"),
    }
    Ok(())
}

#[test]
fn rejected_inputs_and_false_proofs() -> Result<()> {
    let cases = include_str!("../tests/rejections.jsonl");
    assert_eq!(cases.lines().count(), 92);
    for (i, line) in cases.lines().enumerate() {
        let case: V = serde_json::from_str(line)?;
        // Two formerly oversized inputs now have certified routes. Keep
        // their exact migration fixtures and require full positive replay.
        let p = &case["input"];
        if case["op"] == "input"
            && *p == j!({"domains":{"x":{"range":[0,4096]}},"where":true,"ask":"count"})
        {
            assert_eq!(language::parse(&language::render(p)?)?, *p);
            assert_eq!(generate(p, true)?.certificate["answer"], 4097);
            continue;
        }
        if case["op"] == "generate"
            && *p == j!({"domains":{"x":{"range":[1,257]}},"where":true,"ask":"all"})
        {
            let b = generate(p, true)?.certificate;
            assert_eq!(
                b["answer"],
                V::Array((1..=257).map(|x| j!({"x":x})).collect())
            );
            let mut bad = b.clone();
            bad["answer"][256]["x"] = j!(256);
            assert!(verify::prepare(p, bad.clone(), Judgment::Validity, 0).is_err());
            bad["answer"][256]["x"] = j!(258);
            let case = verify::prepare(p, bad, Judgment::Validity, 0)?;
            reject_lean(&case.code, &case.targets);
            continue;
        }
        let error = attempt(&case).expect_err(line).to_string();
        if case["lean_error"] == true {
            assert!(
                error.contains("Submission.lean:") && error.contains("error:"),
                "{} {error}",
                i + 1
            );
        }
        assert!(
            !error.contains("timed out") && !error.contains("starting "),
            "{} {error}",
            i + 1
        );
    }
    Ok(())
}

#[test]
fn grids_and_boundaries() -> Result<()> {
    let mut problems = family::expand(&example("family"))?;
    assert_eq!(problems.len(), 32);
    problems.extend(family::expand(&example("intervals"))?);
    assert_eq!(problems.len(), 128);
    let m = 10i128.pow(30);
    for expr in [
        j!(["free"]),
        j!(["le", 1, -9]),
        j!(["le", -1, 3]),
        j!(["square", m]),
        j!(["square", m - 1]),
        j!(["and", ["le", 1, m], ["le", -1, m]]),
        j!(["move", m, ["le", -1, -m]]),
        j!(["and", ["le", 1, -3], ["le", -1, 3]]),
    ] {
        for q in [
            "one", "unique", "all", "min", "max", "classify", "count", "prove-le",
        ] {
            let mut p = j!({"where":expr,"ask":q});
            if q == "prove-le" {
                p["bound"] = j!(0);
            }
            problems.push(p);
        }
    }
    let rows = certify(problems)?;
    assert_eq!(rows.len(), 192);
    assert_eq!(
        rows[..128].iter().filter(|r| has(r, "refutation")).count(),
        48
    );
    assert_eq!(rows[26]["answer"], j!(["set", -3, 3]));
    assert_eq!(rows[25]["refutation"], j!(["two", -3, 3]));
    assert_eq!(rows[18]["answer"], j!(["set"]));
    assert_eq!(rows[9]["answer"], 0);
    assert_eq!(rows[174]["answer"], value(2 * m + 1));
    Ok(())
}

#[test]
fn every_boolean_relation() -> Result<()> {
    let mut problems = vec![];
    let mut wanted = vec![];
    for mask in 0..16 {
        let mut table = vec![];
        let mut rows = vec![];
        for i in 0..4 {
            if mask & (1 << i) == 0 {
                continue;
            }
            let (x, y) = (i & 2 != 0, i & 1 != 0);
            table.push(j!([x, y]));
            rows.push(j!({"x":x,"y":y}));
        }
        wanted.push(j!(rows));
        problems.push(j!({"domains":{"y":[false,true],"x":[false,true]},"where":["table",[["var","x"],["var","y"]],table],"ask":"all"}));
    }
    for (b, expected) in certify(problems)?.into_iter().zip(wanted) {
        assert_eq!(b["answer"], expected);
    }
    Ok(())
}

// Fixed seeds keep any counterexample reproducible in CI.
struct Samples(u64);
impl Samples {
    fn next(&mut self, n: i64) -> i64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1);
        ((self.0 >> 32) as i64) % n
    }
    fn expr(&mut self, depth: u8) -> V {
        if depth == 0 {
            return j!(["le", self.next(11) - 5, self.next(41) - 20]);
        }
        match self.next(3) {
            0 => j!(["move", self.next(21) - 10, self.expr(depth - 1)]),
            1 => j!(["reflect", self.expr(depth - 1)]),
            _ => j!(["and", self.expr(depth - 1), self.expr(depth - 1)]),
        }
    }
}

#[test]
fn scalar_truth_at_131000_points() -> Result<()> {
    fn holds(e: &V, x: i64) -> bool {
        match e[0].as_str().unwrap() {
            "le" => e[1].as_i64().unwrap() * x <= e[2].as_i64().unwrap(),
            "move" => holds(&e[2], x - e[1].as_i64().unwrap()),
            "reflect" => holds(&e[1], -x),
            "and" => holds(&e[1], x) && holds(&e[2], x),
            _ => unreachable!(),
        }
    }
    let mut rng = Samples(7821);
    for _ in 0..1000 {
        let e = rng.expr(4);
        let b = generate::band(&e)?;
        for x in -65..=65 {
            assert_eq!(holds(&e, x), b.contains(&Z::from(x)), "{e} at {x}");
        }
    }
    Ok(())
}

#[test]
fn signed_lines_against_direct_enumeration() -> Result<()> {
    let mut rng = Samples(42);
    let form = |a, b| j!(["add", ["mul", a, ["var", "x"]], ["mul", b, ["var", "y"]]]);
    for _ in 0..300 {
        let [mut a, b, c, d] = std::array::from_fn(|_| rng.next(11) - 5);
        if a == 0 && b == 0 {
            a = 1;
        }
        let n = rng.next(21) - 10;
        let second = (rng.next(3) == 0).then(|| rng.next(17) - 8);
        let modulus = (rng.next(2) == 0).then(|| (1 + rng.next(6), rng.next(7) - 1));
        let mut terms = vec![j!("and"), j!(["eq", form(a, b), n])];
        if let Some(m) = second {
            terms.push(j!(["eq", form(c, d), m]));
        }
        if let Some((m, r)) = modulus {
            terms.push(j!([
                "eq",
                ["mod", ["sub", ["var", "x"], ["var", "y"]], m],
                r
            ]));
        }
        terms.extend([
            j!(["lt", -5, ["var", "x"]]),
            j!(["le", ["var", "x"], 4]),
            j!(["ge", ["var", "y"], -4]),
            j!(["gt", 5, ["var", "y"]]),
        ]);
        let mut p = j!({"integers":["y","x"],"where":terms,"ask":"all"});
        let mut wanted = vec![];
        for x in -4i64..=4 {
            for y in -4i64..=4 {
                if a * x + b * y == n
                    && second.is_none_or(|m| c * x + d * y == m)
                    && modulus.is_none_or(|(m, r)| (x - y).rem_euclid(m) == r)
                {
                    wanted.push((x, y));
                }
            }
        }
        let answer = &propose(&p)?["answer"];
        let coord = |k: &str, i: i64| {
            answer["origin"][k].as_i64().unwrap() + i * answer["step"][k].as_i64().unwrap()
        };
        let indices = answer["lower"].as_i64().unwrap()..=answer["upper"].as_i64().unwrap();
        let mut actual: Vec<_> = indices
            .take(82)
            .map(|i| (coord("x", i), coord("y", i)))
            .collect();
        actual.sort();
        assert_eq!(actual, wanted, "{p}");
        p["ask"] = j!("count");
        assert_eq!(propose(&p)?["answer"], wanted.len());
        p["cost"] = form(c, d);
        for q in ["min", "max"] {
            p["ask"] = j!(q);
            let result = propose(&p)?;
            if wanted.is_empty() {
                assert!(has(&result, "refutation"));
                continue;
            }
            let point = &result["answer"];
            let (x, y) = (point["x"].as_i64().unwrap(), point["y"].as_i64().unwrap());
            assert!(wanted.contains(&(x, y)));
            let costs = wanted.iter().map(|(x, y)| c * x + d * y);
            assert_eq!(
                Some(c * x + d * y),
                if q == "min" { costs.min() } else { costs.max() }
            );
        }
    }
    Ok(())
}
#[test]
fn wire_and_binding_restrictions() {
    for s in [
        r#"{"a":1,"\u0061":2}"#,
        r#"{"\u0000parameter":0}"#,
        r#"{"$serde_json::private::Number":"5"}"#,
        "1.0",
        "1e5",
        &" ".repeat(65537),
    ] {
        assert!(parse_json(s).is_err());
    }
    let p = j!({"where":["square",9],"ask":"one"});
    for (field, v) in [
        ("problem", example("roots")),
        ("answer", j!(true)),
        ("validity", j!(["member", 0])),
        ("extra", j!(0)),
        ("normal", j!(3.0)),
        ("answer", j!("0)\naxiom bad : False")),
        ("coherence", j!(["total"])),
    ] {
        let mut b = propose(&p).unwrap();
        b[field] = v;
        assert!(verify::prepare(&p, b, Judgment::All, 0).is_err());
    }
}

#[test]
fn alternative_answers_and_separate_judgments() -> Result<()> {
    let p = j!({"where":["square",9],"ask":"one"});
    let mut b = propose(&p)?;
    assert_eq!(b["answer"], -3);
    b["answer"] = j!(3);
    let checked = verify(&p, &b, Check::default())?;
    assert_eq!(
        checked.certificate["provenance"]["axioms"]["coverage"],
        j!([])
    );
    b["answer"] = j!(4);
    verify(
        &p,
        &b,
        Check {
            only: Judgment::Coherence,
            ..Check::default()
        },
    )?;
    b["answer"] = j!(3);
    b["coherence"] = j!(["exists", 4]);
    verify(
        &p,
        &b,
        Check {
            only: Judgment::Validity,
            ..Check::default()
        },
    )?;
    let p = example("roots");
    let mut b = propose(&p)?;
    b["answer"] = j!(["set", 3, -3, 3]);
    verify(&p, &b, Check::default())?;
    Ok(())
}

#[test]
fn scopes_claims_and_costs() -> Result<()> {
    let (a, b) = (j!(["var", "a"]), j!(["var", "b"]));
    let p = j!({"domains":{"a":[true,false],"b":[true,false]},"where":["implies",a,b],"ask":"prove","claim":["if",a,["implies",b,true],true]});
    let report = audit(
        &p,
        Some(&j!({"forbidden":["and",a,["not",b]]})),
        false,
        None,
    )?;
    let empty: Set<_> = obj(&report)?
        .iter()
        .filter(|(_, r)| r["coverage"]["status"] == "empty")
        .map(|(k, _)| k.as_str())
        .collect();
    assert_eq!(empty, Set::from(["/claim/2/1=false", "probe/forbidden"]));
    assert_eq!(
        report["/claim/2/1=true"]["coverage"]["witness"],
        j!({"a":true,"b":true})
    );
    let mut l = example("sum");
    let mut r = example("diagonal");
    assert_eq!(propose(&l)?["answer"], propose(&r)?["answer"]);
    assert_eq!(compare(&l, &r, None)?["field"], "rule");
    for (field, key, q, x, y) in [
        (
            "scope",
            "domains",
            "count",
            l["domains"].clone(),
            j!({"x":[1],"y":[1]}),
        ),
        ("cost", "cost", "max", j!(["var", "x"]), j!(["var", "y"])),
        (
            "claim",
            "claim",
            "prove",
            j!(["lt", ["var", "x"], ["var", "y"]]),
            j!(false),
        ),
    ] {
        l = example("sum");
        l["ask"] = j!(q);
        l[key] = x;
        r = l.clone();
        r[key] = y;
        let diff = compare(&l, &r, None)?;
        assert_eq!(diff["field"], field);
        assert!(has(&diff["provenance"]["axioms"], "difference"));
    }
    Ok(())
}

// Substitute a working compiler for another question, keeping the original
// reference and target. Lean must reject each semantic change.
#[test]
fn compiler_mutations() -> Result<()> {
    let sum = example("sum");
    let (x, y) = (j!(["var", "x"]), j!(["var", "y"]));
    let with = |p: &V, k: &str, v: V| {
        let mut p = p.clone();
        p[k] = v;
        p
    };
    let le = with(&sum, "where", j!(["le", x, y]));
    let cheapest = with(&with(&sum, "ask", j!("min")), "cost", x.clone());
    let claim = with(
        &with(&sum, "ask", j!("prove")),
        "claim",
        le["where"].clone(),
    );
    let one = with(&sum, "ask", j!("one"));
    let scalar = j!({"where":["le",1,3],"ask":"one"});
    for (p, wrong) in [
        (&sum, example("diagonal")),
        (
            &sum,
            with(
                &sum,
                "domains",
                j!({"x":{"range":[0,9]},"y":{"range":[0,10]}}),
            ),
        ),
        (&sum, with(&sum, "where", j!(true))),
        (&le, with(&le, "where", j!(["lt", x, y]))),
        (&le, with(&le, "where", j!(["le", y, x]))),
        (&one, with(&one, "ask", j!("unique"))),
        (&cheapest, with(&cheapest, "cost", j!(["add", x, 1]))),
        (&cheapest, with(&cheapest, "ask", j!("max"))),
        (&claim, with(&claim, "claim", j!(["le", y, x]))),
        (&scalar, with(&scalar, "where", j!(["free"]))),
    ] {
        let expected = model::Model::new(p, false)?;
        let mutant = model::Model::new(&wrong, false)?;
        let case = verify::prepare(p, j!({"problem":p}), Judgment::Fidelity, 0)?;
        let code = case.code.replacen(&expected.defs, &mutant.defs, 1);
        assert_ne!(code, case.code);
        reject_lean(&code, &case.targets);
    }
    let case = verify::prepare(&scalar, j!({"problem":scalar}), Judgment::Fidelity, 0)?;
    reject_lean(&case.code.replace("Ask.one", "Ask.unique"), &case.targets);
    Ok(())
}
pub(crate) fn reject_lean(code: &str, names: &[String]) {
    let error = replay::check(&(replay::HEADER.to_owned() + code), names)
        .unwrap_err()
        .to_string();
    assert!(
        error.contains("Submission.lean:") && error.contains("error:"),
        "{error}"
    );
}

#[test]
fn integer_reductions_and_multiple_equations() -> Result<()> {
    let grid = family::expand(&example("packs"))?;
    let count = &grid[6];
    let b = propose(count)?;
    assert_eq!(b["answer"], 166667);
    let case = verify::prepare(count, b, Judgment::All, 0)?;
    let broken = case.code.replacen(" * _k)", " * _k * 2)", 1);
    assert_ne!(broken, case.code);
    reject_lean(&broken, &case.targets);
    let (x, y, z) = (j!(["var", "x"]), j!(["var", "y"]), j!(["var", "z"]));
    let f = j!({"integers":["x","y","z"],"parameters":{"n":[-1,4,108]},
        "where":["and",["eq",["add",["mul",4,x],["mul",6,y]],"$n"],["eq",z,["sub",x,y]],
        ["eq",["mod",z,5],2],["ge",x,0],["ge",y,0]],"questions":[{"ask":"count"},{"ask":"min","cost":z}]});
    let proof = family::prove(&f, None, None)?;
    assert!(has(&proof["provenance"]["axioms"], "Family1.verified"));
    let rows = family::certify(&f, None, false)?;
    assert_eq!(rows[4]["answer"], 10);
    assert_eq!(rows[5]["answer"], j!({"x":0,"y":18,"z":-18}));
    Ok(())
}

#[test]
fn finite_limits_and_empty_products() -> Result<()> {
    let (mut bits, mut digits, mut ones) = (j!({}), j!({}), j!({}));
    let mut sum = vec![j!("add")];
    for i in 0..12 {
        bits[format!("b{i}")] = j!([false, true]);
        digits[format!("d{i}")] = j!({"range":[0,1]});
        ones[format!("d{i}")] = j!(1);
        sum.push(j!(["var", format!("d{i}")]));
    }
    let cases = [
        (
            j!({"domains":{"x":{"range":[1,4096]}},"where":true,"ask":"max","cost":["var","x"]}),
            j!({"x":4096}),
        ),
        (
            j!({"domains":bits,"where":["or",["var","b0"],["var","b1"]],"ask":"count"}),
            j!(3072),
        ),
        (
            j!({"domains":digits,"where":true,"ask":"max","cost":sum}),
            ones,
        ),
        (
            j!({"domains":{"x":{"range":[1,256]}},"where":true,"ask":"all"}),
            V::Array((1..=256).map(|x| j!({"x":x})).collect()),
        ),
        (j!({"domains":{},"where":true,"ask":"all"}), j!([{}])),
        (j!({"domains":{"x":[]},"where":true,"ask":"all"}), j!([])),
    ];
    for (p, answer) in cases {
        assert_eq!(generate(&p, false)?.certificate["answer"], answer);
    }
    Ok(())
}

#[test]
fn universal_evaluators_outside_the_sample_grids() -> Result<()> {
    for (name, cases) in [
        (
            "family",
            [
                ("Family3.evaluate 49", "(some (-7), some (some 2))"),
                ("Family7.evaluate 47", "(none, some ())"),
                ("Family7.evaluate 49", "(some (-7), none)"),
            ],
        ),
        (
            "estimation",
            [
                ("Family3.evaluate 4", "(some 0, some (some 3))"),
                ("Family5.evaluate 1", "(some 0, some 1)"),
                ("Family7.evaluate (-2)", "(none, some ())"),
            ],
        ),
        (
            "regression",
            [
                ("Family3.evaluate 4", "(some (1 / 2), some (some 2))"),
                ("Family5.evaluate (-2)", "(some (-1), some 3)"),
                ("Family7.evaluate (-1)", "(some (-2), none)"),
            ],
        ),
        (
            "moments",
            [
                ("Family3.evaluate 4", "(some (1 / 16), some (some 2))"),
                ("Family5.evaluate 5", "(some (1 / 25), some (1 / 5))"),
                ("Family7.evaluate (-2)", "(some (1 / 4), none)"),
            ],
        ),
        (
            "events",
            [
                ("Family3.evaluate 6", "(some (1 / 7), some (some 2))"),
                ("Family5.evaluate 4", "(some (1 / 5), some (4 / 5))"),
                ("Family7.evaluate (-1)", "(none, some ())"),
            ],
        ),
        (
            "ratios",
            [
                ("Family3.evaluate 4", "(some 8, some (some 2))"),
                ("Family5.evaluate (-2)", "(some (-4), some 4)"),
                ("Family7.evaluate 1", "(some 2, some ())"),
            ],
        ),
        (
            "fractions",
            [
                ("Family3.evaluate 2", "(some (1 / 2), some (some 2))"),
                ("Family5.evaluate (-4)", "(some (-1 / 4), some 1)"),
                ("Family7.evaluate 7", "(some (1 / 7), some ())"),
            ],
        ),
        (
            "unions",
            [
                (
                    "Family3.evaluate 1000000000000",
                    "(some 0, some (some 1000000000000))",
                ),
                ("Family1.evaluate 1", "(some 0, some 0)"),
                ("Family7.evaluate 2", "(some 0, none)"),
            ],
        ),
        (
            "powers",
            [
                ("Family3.evaluate 81", "(some (-3), some (some 2))"),
                ("Family3.evaluate 82", "(none, some (some 0))"),
                ("Family7.evaluate 625", "(some (-5), none)"),
            ],
        ),
        (
            "quadratics",
            [
                ("Family3.evaluate (-16)", "(some 4, some (some 2))"),
                ("Family3.evaluate 18", "(none, some (some 0))"),
                ("Family7.evaluate (-48)", "(some 6, none)"),
            ],
        ),
        (
            "intervals",
            [
                (
                    "Family3.evaluate 1 (10^30) 4",
                    "(some 3, some (some 1000000000000000000000000000002))",
                ),
                ("Family3.evaluate (-2) 12 4", "(some 3, some none)"),
                (
                    "Family6.evaluate 0 (-1) 4",
                    "(none, some (Problema.Ask.Shape.empty))",
                ),
            ],
        ),
        (
            "split",
            [
                ("Family3.evaluate 17", "(some (0, 17), some (some 18))"),
                ("Family5.evaluate 17", "(some (0, 17), some (8, 9))"),
                ("Family7.evaluate (-1)", "(none, some ())"),
            ],
        ),
    ] {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("Family.lean");
        let f = example(name);
        let report = family::prove(&f, None, Some(&path))?;
        assert_eq!(report["parameters"], j!(sorted(&f["parameters"])?));
        let targets = &report["provenance"]["axioms"];
        assert_eq!(obj(targets)?.len(), if name == "split" { 40 } else { 41 });
        for i in 0..8 {
            for goal in ["faithful", "coverage", "resolved", "verified", "covered"] {
                assert!(has(targets, &format!("Family{i}.{goal}")));
            }
        }
        let mut source = fs::read_to_string(&path)?
            .split("#print")
            .next()
            .unwrap()
            .to_owned();
        for (call, _) in cases {
            source += &format!("#eval (({call}).support.value, ({call}).answer.value)\n");
        }
        fs::write(&path, source)?;
        let result = std::process::Command::new("lake")
            .args(["env", "lean"])
            .arg(path)
            .output()?;
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stdout)
        );
        assert_eq!(
            std::str::from_utf8(&result.stdout)?
                .lines()
                .collect::<Vec<_>>(),
            cases.map(|(_, v)| v)
        );
    }
    Ok(())
}

#[test]
fn symbolic_scope_is_independent_of_samples() -> Result<()> {
    let mut f = j!({"parameters":{"b":[4096],"k":[0]},"domains":{"x":{"range":["$k","$b"]},"flag":[false,true]},
        "where":["table",[["var","x"],["var","flag"]],[["$b",true]]],
        "questions":[{"ask":"min","cost":["if",["var","flag"],"$k","$b"]}]});
    assert!(family::expand(&f).is_err());
    let report = family::prove(&f, None, None)?;
    f["parameters"] = j!({"k":[7],"b":[4]});
    assert_eq!(family::prove(&f, Some(&report), None)?, report);
    Ok(())
}

#[test]
fn operators_and_quoted_labels_are_data() -> Result<()> {
    let (x, y) = (j!(["var", "x"]), j!(["var", "y"]));
    let label = "\" ] axiom bad : False --";
    let p = j!({"domains":{"α":[label],"y":[2],"x":[-3,0]},
        "where":["and",["table",[x,["var","α"]],[[-3,label]]],["distinct",x,y,5],
            ["or",["gt",x,y],["ne",x,y],["not",["eq",x,y]]],["implies",["lt",x,y],["ge",y,x]]],
        "ask":"max","cost":["if",["le",0,y],["max",["abs",x],["min",["mod",x,2],["sub",x,y]]],["add",x,["mul",x,y,-3],3]]});
    let dir = tempfile::tempdir()?;
    let path = dir.path().join("Operators.lean");
    let b = verify(
        &p,
        &propose(&p)?,
        Check {
            emit: Some(&path),
            ..Check::default()
        },
    )?
    .certificate;
    assert_eq!(b["answer"], j!({"x":-3,"y":2,"α":label}));
    assert_eq!(language::parse(string(&b["fidelity"])?)?, p);
    // The label is data: it appears only inside string literals, such as the
    // texts quoted by `stated`.
    assert!(!outside_strings(&fs::read_to_string(path)?).contains("axiom bad"));
    Ok(())
}

// A Lean source without the contents of its string literals.
fn outside_strings(text: &str) -> String {
    let (mut out, mut inside, mut chars) = (String::new(), false, text.chars());
    while let Some(c) = chars.next() {
        match (inside, c) {
            (true, '\\') => {
                chars.next();
            }
            (true, '"') | (false, '"') => inside = !inside,
            (true, _) => (),
            (false, c) => out.push(c),
        }
    }
    out
}

#[test]
fn quadratic_roots_and_degeneracies() -> Result<()> {
    for a in -5..=5 {
        for b in -5..=5 {
            for c in -5..=5 {
                let p = j!({"where":["quadratic",a,b,c],"ask":"all"});
                let got = propose(&p)?;
                if (a, b, c) == (0, 0, 0) {
                    assert_eq!(got["answer"], j!(["span", null, null]));
                    continue;
                }
                // Outside [-12,12] the leading nonzero term dominates.
                let mut roots = vec![j!("set")];
                roots.extend(
                    (-12..=12)
                        .filter(|x| a * x * x + b * x + c == 0)
                        .map(|x| j!(x)),
                );
                assert_eq!(got["answer"], j!(roots), "{p}");
                assert_eq!(got["coverage"]["status"] == "empty", roots.len() == 1);
            }
        }
    }
    Ok(())
}

#[test]
fn quadratic_certificates_bind_all_coefficients() -> Result<()> {
    let mut f = example("quadratics");
    f["parameters"] = j!({"a":[1],"b":[-1],"c":[-6],"z":[2]});
    f["where"] = j!(["quadratic", "$a", "$b", "$c"]);
    f["questions"][7]["bound"] = j!("$z");
    let report = family::prove(&f, None, None)?;
    assert_eq!(report["parameters"], j!(["a", "b", "c", "z"]));
    assert!(has(&report["provenance"]["axioms"], "Family7.criterion"));
    let ps = family::expand(&f)?;
    let bs = certify(ps.clone())?;
    assert_eq!(bs[2]["answer"], j!(["set", -2, 3]));
    assert_eq!(bs[3]["answer"], 2);
    assert_eq!(bs[4]["answer"], -2);
    assert_eq!(bs[5]["answer"], 3);
    assert!(has(&bs[7], "refutation"));
    for (i, field, bad) in [
        (2, "answer", j!(["span", -2, 3])),
        (3, "normal", j!(4)),
        (4, "answer", j!(3)),
        (5, "answer", j!(-2)),
    ] {
        let mut b = bs[i].clone();
        b[field] = bad;
        let case = verify::prepare(&ps[i], b, Judgment::Validity, 0)?;
        reject_lean(&case.code, &case.targets);
    }
    let mut other = ps[2].clone();
    other["where"][2] = j!(1);
    let diff = compare(&ps[2], &other, None)?;
    assert_eq!(diff["field"], "rule");
    let old = model::Model::new(&ps[2], false)?;
    let wrong = model::Model::new(&other, false)?;
    let case = verify::prepare(&ps[2], j!({"problem":ps[2]}), Judgment::Fidelity, 0)?;
    let altered = case.code.replacen(&old.defs, &wrong.defs, 1);
    assert_ne!(altered, case.code);
    reject_lean(&altered, &case.targets);
    Ok(())
}

#[test]
fn signed_powers_against_enumeration() -> Result<()> {
    for d in -6i32..=6 {
        for y in -12i64..=12 {
            let p = j!({"where":["power",d,y],"ask":"all"});
            let b = propose(&p)?;
            if d == 0 && y == 1 {
                assert_eq!(b["answer"], j!(["span", null, null]));
                continue;
            }
            // Every nonconstant integral solution has magnitude at most 12.
            let mut xs = vec![j!("set")];
            for x in -12i64..=12 {
                let t = x.pow(d.unsigned_abs());
                if (d >= 0 && t == y) || (d < 0 && t * y == 1) {
                    xs.push(j!(x));
                }
            }
            assert_eq!(b["answer"], j!(xs), "{p}");
            assert_eq!(b["coverage"]["status"] == "empty", xs.len() == 1);
        }
    }
    Ok(())
}

#[test]
fn signed_powers_across_the_interface() -> Result<()> {
    let mut f = example("powers");
    f["parameters"] = j!({"d":[-3],"n":[-1],"z":[-1]});
    f["where"] = j!(["power", "$d", "$n"]);
    f["questions"][7]["bound"] = j!("$z");
    let report = family::prove(&f, None, None)?;
    assert_eq!(report["parameters"], j!(["d", "n", "z"]));
    assert!(has(&report["provenance"]["axioms"], "Family7.criterion"));
    let bs = certify(family::expand(&f)?)?;
    assert_eq!(bs[1]["answer"], -1);
    assert_eq!(bs[7]["answer"], true);

    let m = 10i128.pow(30);
    let all = |d: i128, n: i128| j!({"where":["power",d,n],"ask":"all"});
    let ps = vec![
        all(m, 1),
        all(1 - m, -1),
        all(m, 0),
        all(0, 1),
        all(1, m),
        all(-2, 0),
        all(100, 16),
    ];
    let bs = certify(ps.clone())?;
    for (b, roots) in bs.iter().zip([
        j!(["set", -1, 1]),
        j!(["set", -1]),
        j!(["set", 0]),
        j!(["span", null, null]),
        j!(["set", m]),
        j!(["set"]),
        j!(["set"]),
    ]) {
        assert_eq!(b["answer"], roots);
    }
    for (field, bad) in [
        ("answer", j!(["set", 1])),
        ("normal", j!([1, true, false])),
        ("normal", j!([0, true, true])),
    ] {
        let mut b = bs[0].clone();
        b[field] = bad;
        let c = verify::prepare(&ps[0], b, Judgment::Validity, 0)?;
        reject_lean(&c.code, &c.targets);
    }
    let mut b = bs[0].clone();
    b["normal"] = j!([m, true, true]);
    assert!(verify::prepare(&ps[0], b, Judgment::Validity, 0).is_err());
    let diff = compare(&all(m, 2), &all(1, 2), None)?;
    assert_eq!(diff["assignment"], j!({"x":2}));
    let claim = |z| j!({"where":["power",m,1],"ask":"prove-le","bound":z});
    assert_eq!(compare(&claim(0), &claim(1), None)?["field"], "claim");
    Ok(())
}

#[test]
fn interval_algebra_against_direct_integer_tests() -> Result<()> {
    for a in -3..=3 {
        for b in -3..=3 {
            for k in -3..=3 {
                let left = j!(["or", ["le", a, b], ["not", ["le", b, k]]]);
                let right = j!(["and", ["le", -1, 1], ["le", 1, 1]]);
                let e = j!(["move", k, ["reflect", ["except", left, right]]]);
                let runs = unions::runs(&e)?;
                for r in &runs {
                    assert!(!r.empty());
                }
                for w in runs.windows(2) {
                    assert!(w[0].hi.as_ref().unwrap() + 1 < *w[1].lo.as_ref().unwrap());
                }
                let mut expected = Vec::new();
                for x in -12i32..=12 {
                    let y = k - x;
                    let hit = (a * y <= b || b * y > k) && y.abs() > 1;
                    assert_eq!(
                        runs.iter().any(|r| r.contains(&Z::from(x))),
                        hit,
                        "{e} at {x}"
                    );
                    if hit {
                        expected.push(x);
                    }
                }
                // Outside this window no atom can change truth value.
                let infinite = expected.contains(&-12) || expected.contains(&12);
                let count = if infinite {
                    j!("infinite")
                } else {
                    j!(expected.len())
                };
                assert_eq!(propose(&j!({"ask":"count","where":e}))?["answer"], count);
                let shape = if infinite {
                    "unbounded"
                } else {
                    match expected.len() {
                        0 => "empty",
                        1 => "singleton",
                        _ => "boundedMany",
                    }
                };
                assert_eq!(propose(&j!({"ask":"classify","where":e}))?["answer"], shape);
                for (q, z) in [("min", expected.first()), ("max", expected.last())] {
                    let z = z.filter(|&&x| x.abs() < 12);
                    let out = propose(&j!({"ask":q,"where":e}))?;
                    assert_eq!(out["answer"], j!(z));
                    assert_eq!(has(&out, "refutation"), z.is_none());
                }
            }
        }
    }
    Ok(())
}

#[test]
fn interval_certificates_bind_gaps_and_tails() -> Result<()> {
    let mut f = example("unions");
    f["parameters"] = j!({"a":[-2],"b":[-2],"k":[3],"z":[5]});
    f["where"] = j!([
        "move",
        "$k",
        ["reflect", ["or", ["le", 1, "$a"], ["le", -1, "$b"]]]
    ]);
    f["questions"][7]["bound"] = j!("$z");
    let report = family::prove(&f, None, None)?;
    assert_eq!(report["parameters"], j!(["a", "b", "k", "z"]));
    assert!(has(&report["provenance"]["axioms"], "Family7.criterion"));
    let ps = family::expand(&f)?;
    let bs = certify(ps.clone())?;
    assert_eq!(
        bs[2]["answer"],
        j!(["union", ["span", null, 1], ["span", 5, null]])
    );
    assert_eq!(bs[3]["answer"], "infinite");
    assert_eq!(bs[4]["refutation"], j!(["improve", 1]));
    assert_eq!(bs[5]["refutation"], j!(["improve", 5]));
    assert_eq!(bs[7]["refutation"], j!(["counterexample", 6]));
    for (i, key, v, only) in [
        (2, "answer", j!(["span", null, null]), Judgment::Validity),
        (2, "normal", j!([[null, 2], [5, null]]), Judgment::Validity),
        (4, "refutation", j!(["improve", 5]), Judgment::Coherence),
        (
            0,
            "coverage",
            j!({"status":"inhabited","witness":2}),
            Judgment::Coverage,
        ),
    ] {
        let mut b = bs[i].clone();
        b[key] = v;
        let c = verify::prepare(&ps[i], b, only, 0)?;
        reject_lean(&c.code, &c.targets);
    }
    let p = j!({"where":["except",["and",["le",-1,0],["le",1,8]],["and",["le",-1,-3],["le",1,5]]],"ask":"count"});
    let correct = generate(&p, true)?.certificate;
    assert_eq!(correct["answer"], 6);
    for (key, v) in [("answer", j!(9)), ("normal", j!([[0, 2], [6, 8], [6, 8]]))] {
        let mut b = correct.clone();
        b[key] = v;
        let c = verify::prepare(&p, b, Judgment::Validity, 0)?;
        reject_lean(&c.code, &c.targets);
    }
    let simpler = j!({"where":p["where"][1],"ask":"count"});
    assert_eq!(compare(&p, &simpler, None)?["assignment"], j!({"x":3}));
    let mut swapped = correct.clone();
    swapped["fidelity"] = j!(language::render(&simpler)?);
    assert!(verify::prepare(&p, swapped, Judgment::All, 0).is_err());
    let c = verify::prepare(&p, correct, Judgment::Fidelity, 0)?;
    reject_lean(
        &c.code.replace("Region.exclude", "Region.reflect"),
        &c.targets,
    );
    for invalid in [
        j!(["except", ["free"]]),
        j!(["or", ["square", 1], ["free"]]),
        j!(["not", false]),
    ] {
        assert!(propose(&j!({"where":invalid,"ask":"all"})).is_err());
    }
    Ok(())
}

#[test]
fn rational_arithmetic_against_integer_identities() -> Result<()> {
    for a in -3i64..=3 {
        for b in -3i64..=3 {
            for c in -3i64..=3 {
                for d in -3i64..=3 {
                    let x = j!(["div", a, b]);
                    let y = j!(["div", c, d]);
                    for (op, num, den) in [
                        ("add", a * d + b * c, b * d),
                        ("sub", a * d - b * c, b * d),
                        ("mul", a * c, b * d),
                        ("div", a * d, b * c),
                    ] {
                        let q = fractions::eval(&j!([op, x, y]))?;
                        if b == 0 || d == 0 || den == 0 {
                            assert!(q.is_none());
                            continue;
                        }
                        let v = q.unwrap().pair();
                        let (n, k) = (v[0].as_i64().unwrap(), v[1].as_i64().unwrap());
                        assert!(k > 0 && n.gcd(&k) == 1);
                        assert_eq!(n * den, k * num);
                    }
                    if b * d != 0 {
                        let le = (a * d - c * b) * (b * d) <= 0;
                        let p = j!({"where":["values",x,y],"ask":"min"});
                        let expected = if le { &x } else { &y };
                        assert_eq!(
                            propose(&p)?["answer"],
                            fractions::eval(expected)?.unwrap().pair()
                        );
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn rational_proofs_bind_operations_order_and_reduced_pairs() -> Result<()> {
    let mut f = example("fractions");
    f["parameters"] = j!({"a":[1],"b":[-2],"c":[3]});
    f["where"] = j!([
        "values",
        ["div", "$a", "$b"],
        ["div", 2, -4],
        ["div", "$a", "$c"],
        ["when", ["ge", "$a", "$b"], ["div", 0, "$b"]],
        ["div", 0, 0]
    ]);
    f["questions"][7]["bound"] = j!(["div", "$a", "$b"]);
    let report = family::prove(&f, None, None)?;
    assert_eq!(report["parameters"], j!(["a", "b", "c"]));
    assert!(has(&report["provenance"]["axioms"], "Family7.criterion"));
    let ps = family::expand(&f)?;
    let bs = certify(ps.clone())?;
    assert_eq!(bs[2]["answer"], j!([[-1, 2], [1, 3], [0, 1]]));
    assert_eq!(bs[3]["answer"], 3);
    assert_eq!(bs[4]["answer"], j!([-1, 2]));
    assert_eq!(bs[5]["answer"], j!([1, 3]));
    assert_eq!(bs[7]["refutation"], j!(["counterexample", [1, 3]]));
    for (i, key, v, only) in [
        (2, "answer", j!([[-1, 2], [1, 3]]), Judgment::Validity),
        (
            2,
            "answer",
            j!([[-1, 2], [1, 3], [0, 1], [9, 1]]),
            Judgment::Validity,
        ),
        (3, "answer", j!(4), Judgment::Validity),
        (4, "answer", j!([0, 1]), Judgment::Validity),
        (5, "answer", j!([-1, 2]), Judgment::Validity),
        (
            7,
            "refutation",
            j!(["counterexample", [-1, 2]]),
            Judgment::Coherence,
        ),
        (
            0,
            "coverage",
            j!({"status":"inhabited","witness":[1,2]}),
            Judgment::Coverage,
        ),
    ] {
        let mut b = bs[i].clone();
        b[key] = v;
        let c = verify::prepare(&ps[i], b, only, 0)?;
        reject_lean(&c.code, &c.targets);
    }
    for bad in [
        j!([-2, 4]),
        j!([1, -2]),
        j!([-1, 0]),
        j!([0, 2]),
        j!([-1]),
        j!("-1/2"),
    ] {
        let mut b = bs[4].clone();
        b["answer"] = bad;
        assert!(verify::prepare(&ps[4], b, Judgment::Validity, 0).is_err());
    }
    let case = verify::prepare(&ps[3], bs[3].clone(), Judgment::Fidelity, 0)?;
    reject_lean(
        &case
            .code
            .replacen("Fraction.Term.div", "Fraction.Term.mul", 1),
        &case.targets,
    );
    let mut b = bs[3].clone();
    b["fidelity"] = j!(b["fidelity"].as_str().unwrap().replacen(" / ", " * ", 1));
    assert!(verify::prepare(&ps[3], b, Judgment::Fidelity, 0).is_err());
    let mut b = bs[2].clone();
    b["answer"] = j!([[0, 1], [-1, 2], [1, 3]]);
    verify::batch(vec![(ps[2].clone(), b)], Check::default())?;
    let smaller = j!({"where":["values",["div",1,-2],["div",1,3]],"ask":"count"});
    assert_eq!(compare(&ps[3], &smaller, None)?["assignment"], j!([0, 1]));
    let mut larger_bound = ps[7].clone();
    larger_bound["bound"] = j!(1);
    assert_eq!(compare(&ps[7], &larger_bound, None)?["field"], "claim");
    Ok(())
}

#[test]
fn rational_guards_and_partial_arithmetic() -> Result<()> {
    let mut cases = vec![];
    for cmp in ["eq", "ne", "lt", "le", "gt", "ge"] {
        cases.push(j!({"where":["values",
            ["when",[cmp,["div",1,3],["div",2,4]],7],
            ["when",[cmp,["div",1,0],1],9]],"ask":"all"}));
    }
    cases.push(j!({"where":["values"],"ask":"count"}));
    cases.push(j!({"where":["values",["mul",0,["div",1,0]]],"ask":"prove-le","bound":["div",1,0]}));
    let bs = certify(cases)?;
    for (b, yes) in bs.iter().zip([false, true, true, true, false, false]) {
        assert_eq!(b["answer"], if yes { j!([[7, 1]]) } else { j!([]) });
    }
    assert_eq!(bs[6]["answer"], 0);
    assert_eq!(bs[7]["answer"], true);
    assert_eq!(bs[7]["coverage"]["status"], "empty");
    for e in [
        j!(["div", 1]),
        j!(["pow", 3, 2]),
        j!(["when", ["le", 0], 1]),
        j!(["var", "x"]),
        j!(true),
    ] {
        assert!(propose(&j!({"where":["values",e],"ask":"one"})).is_err());
    }
    Ok(())
}

#[test]
fn ratios_against_cross_products() -> Result<()> {
    for a in -2..=2 {
        for b in -2..=2 {
            for c in -2..=2 {
                for d in -2..=2 {
                    for r in -2..=2 {
                        let top = j!(["add", ["mul", a, ["var", "x"]], b]);
                        let bottom = j!(["add", ["mul", c, ["var", "x"]], d]);
                        let e = j!(["ratios", ["eq", ["div", top, bottom], r]]);
                        let s = ratios::solve(&e)?;
                        assert!(s.points.len() <= 1);
                        for k in -8..=8 {
                            let q = fractions::Fraction::new(Z::from(k), Z::from(2)).unwrap();
                            assert_eq!(
                                s.contains(&q),
                                c * k + 2 * d != 0 && a * k + 2 * b == r * (c * k + 2 * d),
                                "{e} at {k}/2"
                            );
                        }
                        if let Some(x) = s.first() {
                            assert!(s.contains(&x));
                            let v = x.pair();
                            let (m, n) = (v[0].as_i64().unwrap(), v[1].as_i64().unwrap());
                            assert_ne!(c * m + d * n, 0);
                            assert_eq!(a * m + b * n, r * (c * m + d * n));
                        } else {
                            assert_eq!(s.count(), 0)
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn ratios_exclude_poles_and_certify_infinity() -> Result<()> {
    let x = j!(["var", "x"]);
    let mut f = example("ratios");
    f["parameters"] = j!({"a":[1],"b":[2],"k":[3]});
    let shifted = j!(["add", x, "$k"]);
    f["where"] = j!([
        "ratios",
        [
            "and",
            ["eq", ["div", ["mul", "$a", x], x], "$a"],
            ["eq", ["div", shifted, shifted], ["div", "$b", "$b"]]
        ]
    ]);
    f["questions"][7]["bound"] = j!(["div", "$a", "$b"]);
    let report = family::prove(&f, None, None)?;
    assert_eq!(report["parameters"], j!(["a", "b", "k"]));
    assert!(has(&report["provenance"]["axioms"], "Family7.criterion"));
    let ps = family::expand(&f)?;
    let bs = certify(ps.clone())?;
    assert_eq!(bs[2]["answer"], j!(["rationals-except", [-3, 1], [0, 1]]));
    assert_eq!(bs[3]["answer"], "infinite");
    assert_eq!(bs[6]["answer"], "unbounded");
    assert_eq!(bs[7]["refutation"], j!(["counterexample", [1, 1]]));
    for (i, key, v, only) in [
        (0, "answer", j!([0, 1]), Judgment::Validity),
        (
            0,
            "coverage",
            j!({"status":"inhabited","witness":[-3,1]}),
            Judgment::Coverage,
        ),
        (
            2,
            "answer",
            j!(["rationals-except", [0, 1]]),
            Judgment::Validity,
        ),
        (2, "answer", j!([[-3, 1], [0, 1]]), Judgment::Validity),
        (3, "answer", j!(2), Judgment::Validity),
        (6, "validity", j!(["size", 0]), Judgment::Validity),
        (
            7,
            "refutation",
            j!(["counterexample", [0, 1]]),
            Judgment::Coherence,
        ),
    ] {
        let mut b = bs[i].clone();
        b[key] = v;
        let c = verify::prepare(&ps[i], b, only, 0)?;
        reject_lean(&c.code, &c.targets);
    }
    let mut b = bs[2].clone();
    b["answer"] = j!(["rationals-except", [0, 1], [-3, 1]]);
    verify::batch(vec![(ps[2].clone(), b)], Check::default())?;
    let missing = j!({"problem":ps[2],"answer":["rationals-except",[0,1]],
        "coherence":["total"],"counterexample":[-3,1]});
    let outcome = verify::batch(vec![(ps[2].clone(), missing)], Check::default())?;
    assert!(outcome[0].refuted());
    let mut changed = bs[2].clone();
    changed["fidelity"] = j!(changed["fidelity"]
        .as_str()
        .unwrap()
        .replace(" + 3", " + 4"));
    assert!(verify::prepare(&ps[2], changed, Judgment::Fidelity, 0).is_err());
    Ok(())
}

#[test]
fn ratio_fractional_coefficients_and_claims() -> Result<()> {
    let x = j!(["var", "x"]);
    // (x/2 + 1/3) / (x/4 - 1/5) = 2/3 gives x = -7/5.
    let top = j!(["add", ["mul", ["div", 1, 2], x], ["div", 1, 3]]);
    let bottom = j!(["add", ["mul", ["div", 1, 4], x], ["div", -1, 5]]);
    let tree = j!(["eq", ["div", top, bottom], ["div", 2, 3]]);
    let mut f = example("ratios");
    f["where"] = j!(["ratios", ["or", tree, ["eq", ["div", x, 1], "$n"]]]);
    f["parameters"] = j!({"n":[1]});
    let ps = family::expand(&f)?;
    let bs = certify(ps.clone())?;
    assert_eq!(bs[2]["answer"], j!([[-7, 5], [1, 1]]));
    assert_eq!(bs[4]["answer"], j!([-7, 5]));
    assert_eq!(bs[5]["answer"], j!([1, 1]));
    for (i, key, v) in [
        (4, "answer", j!([1, 1])),
        (5, "answer", j!([-7, 5])),
        (2, "answer", j!([[-7, 5]])),
    ] {
        let mut b = bs[i].clone();
        b[key] = v;
        let case = verify::prepare(&ps[i], b, Judgment::Validity, 0)?;
        reject_lean(&case.code, &case.targets);
    }
    let case = verify::prepare(&ps[2], bs[2].clone(), Judgment::Fidelity, 0)?;
    reject_lean(
        &case
            .code
            .replacen("Fraction.Term.div", "Fraction.Term.add", 1),
        &case.targets,
    );
    let whole = j!({"where":["ratios",["eq",["div",1,1],1]],"ask":"count"});
    let zero = j!({"where":["ratios",["eq",["div",x,1],0]],"ask":"count"});
    assert_eq!(compare(&whole, &zero, None)?["assignment"], j!([1, 1]));
    let claim = |b| j!({"where":["ratios",["eq",["div",x,x],1]],"ask":"prove-le","bound":b});
    assert_eq!(
        compare(&claim(j!(-1)), &claim(j!(0)), None)?["assignment"],
        j!([-1, 2])
    );
    let bad = j!({"where":["ratios",["eq",["div",x,1],["div",1,0]]],"ask":"count"});
    assert_eq!(generate(&bad, false)?.certificate["answer"], 0);
    for tree in [
        j!(["eq", ["div", x, 1], x]),
        j!(["eq", ["div", ["mul", x, x], 1], 2]),
        j!(["eq", x, 0]),
        j!(["or", tree]),
    ] {
        assert!(propose(&j!({"where":["ratios",tree],"ask":"count"})).is_err());
    }
    Ok(())
}

#[test]
fn probabilities_against_equiprobable_tickets() -> Result<()> {
    // Replace weights 1/2, 1, 3/2 by six equiprobable tickets. Compare
    // every triple of events, including zero and full conditioning sets.
    let sets: Vec<Vec<i32>> = (0..8)
        .map(|s| (0..3).filter(|i| s & (1 << i) != 0).collect())
        .collect();
    let event = |xs: &[i32]| {
        let mut v = vec![j!("event")];
        v.extend(xs.iter().map(|x| j!(x)));
        V::Array(v)
    };
    for a in &sets {
        for b in &sets {
            for g in &sets {
                let w = j!(["weights", ["div", 1, 2], 1, ["div", 3, 2]]);
                let e = j!([
                    "probabilities",
                    w,
                    ["chance", event(a), event(g)],
                    ["independent", event(a), event(b), event(g)]
                ]);
                let tickets: Vec<_> = [0, 1, 1, 2, 2, 2]
                    .into_iter()
                    .filter(|x| g.contains(x))
                    .collect();
                let n = tickets.len();
                let x = tickets.iter().filter(|i| a.contains(i)).count();
                let y = tickets.iter().filter(|i| b.contains(i)).count();
                let z = tickets
                    .iter()
                    .filter(|i| a.contains(i) && b.contains(i))
                    .count();
                let values = probability::values(&e)?;
                if n == 0 {
                    assert_eq!(values, [None, None]);
                } else {
                    let d = x.gcd(&n);
                    assert_eq!(values[0].as_ref().unwrap().pair(), j!([x / d, n / d]));
                    assert_eq!(
                        values[1].as_ref().unwrap().pair(),
                        j!([usize::from(z * n == x * y), 1])
                    );
                }
            }
        }
    }
    Ok(())
}

#[test]
fn probabilities_conditioning_and_independence() -> Result<()> {
    let a = j!(["event", 0, 1]);
    let b = j!(["event", 0, 2]);
    let g = j!(["union", a, b]);
    let fair = j!(["weights", 1, 1, 1, 1]);
    let ps = vec![
        j!({"where":["probabilities",fair,["chance",a,g],["chance",b,g],
             ["independent",a,b],["independent",a,b,g]],"ask":"all"}),
        j!({"where":["probabilities",fair,["chance",a,g]],"ask":"unique"}),
        j!({"where":["probabilities",fair,["chance",a]],"ask":"unique"}),
        j!({"where":["probabilities",fair,["independent",a,b,["event"]]],"ask":"one"}),
        j!({"where":["probabilities",["weights"],["chance",["full"]]],"ask":"all"}),
        j!({"where":["probabilities",fair],"ask":"count"}),
        j!({"where":["probabilities",fair,["chance",b]],"ask":"prove-le","bound":["div",1,0]}),
    ];
    let bs = certify(ps.clone())?;
    assert_eq!(bs[0]["answer"], j!([[2, 3], [1, 1], [0, 1]]));
    assert_eq!(bs[1]["answer"], j!([2, 3]));
    assert_eq!(bs[2]["answer"], j!([1, 2]));
    assert_eq!(bs[3]["refutation"], j!(["empty"]));
    assert_eq!(bs[4]["answer"], j!([]));
    assert_eq!(bs[5]["answer"], 0);
    assert_eq!(bs[6]["refutation"], j!(["counterexample", [1, 2]]));
    assert_eq!(compare(&ps[1], &ps[2], None)?["assignment"], j!([2, 3]));
    for (i, key, val, only) in [
        (0, "answer", j!([[2, 3], [1, 1]]), Judgment::Validity),
        (1, "answer", j!([1, 2]), Judgment::Validity),
        (
            3,
            "coverage",
            j!({"status":"inhabited","witness":[0,1]}),
            Judgment::Coverage,
        ),
        (
            6,
            "refutation",
            j!(["counterexample", [2, 3]]),
            Judgment::Coherence,
        ),
    ] {
        let mut bad = bs[i].clone();
        bad[key] = val;
        let c = verify::prepare(&ps[i], bad, only, 0)?;
        reject_lean(&c.code, &c.targets);
    }
    // Changing the conditioning event preserves the number of answers
    // but changes its probability. Fidelity has to catch this independently.
    let c = verify::prepare(&ps[1], bs[1].clone(), Judgment::Fidelity, 0)?;
    reject_lean(&c.code.replacen("||", "&&", 1), &c.targets);
    let mut bad = bs[1].clone();
    bad["fidelity"] = j!(bad["fidelity"]
        .as_str()
        .unwrap()
        .replace("union", "intersection"));
    assert!(verify::prepare(&ps[1], bad, Judgment::Fidelity, 0).is_err());
    Ok(())
}

#[test]
fn probability_space_boundaries() -> Result<()> {
    let mut ws = vec![j!("weights")];
    ws.extend(vec![j!(1); 64]);
    let edge = j!({"where":["probabilities",ws,["chance",["event",63,63]]],"ask":"unique"});
    assert_eq!(certify(vec![edge])?[0]["answer"], j!([1, 64]));
    ws.push(j!(1));
    for e in [
        j!(["probabilities"]),
        j!(["probabilities", ws]),
        j!(["probabilities", ["weights", 1], ["chance", ["event", 1]]]),
        j!(["probabilities", ["weights", 1], ["chance", ["event", -1]]]),
        j!(["probabilities", ["weights", 1], ["chance", ["event", true]]]),
        j!(["probabilities", ["weights", 1], ["chance", ["full", 0]]]),
        j!([
            "probabilities",
            ["weights", 1],
            ["chance", ["intersection", ["full"]]]
        ]),
        j!(["probabilities", ["weights", 1], ["independent", ["full"]]]),
        j!([
            "probabilities",
            ["weights", 1],
            ["chance", ["full"], ["full"], ["full"]]
        ]),
        j!([
            "probabilities",
            ["weights", ["div", 1]],
            ["chance", ["full"]]
        ]),
    ] {
        assert!(propose(&j!({"where":e,"ask":"one"})).is_err());
    }
    Ok(())
}

#[test]
fn moments_against_centered_observations() -> Result<()> {
    // All 729 pairs of three-outcome columns on {-1,0,1}. Expand the
    // weights into six equally likely observations and center them directly.
    let samples: Vec<[i32; 3]> = (0..27)
        .map(|n| [n % 3 - 1, n / 3 % 3 - 1, n / 9 - 1])
        .collect();
    let tickets = |[a, b, c]: [i32; 3]| [a, b, b, c, c, c];
    let column = |[a, b, c]: [i32; 3]| j!(["values", a, b, c]);
    let ratio = |a: i32, b: i32| {
        let d = a.gcd(&b);
        j!([a / d, b / d])
    };
    for &xs in &samples {
        for &ys in &samples {
            let (x, y) = (tickets(xs), tickets(ys));
            let (sx, sy) = (x.iter().sum::<i32>(), y.iter().sum::<i32>());
            let v: i32 = x.iter().map(|x| (6 * x - sx).pow(2)).sum();
            let c: i32 = x
                .iter()
                .zip(y)
                .map(|(x, y)| (6 * x - sx) * (6 * y - sy))
                .sum();
            let p = j!([
                "moments",
                ["weights", ["div", 1, 2], 1, ["div", 3, 2]],
                ["expectation", column(xs)],
                ["variance", column(xs)],
                ["covariance", column(xs), column(ys)],
                ["covariance", column(ys), column(xs)]
            ]);
            let values = moments::values(&p)?
                .into_iter()
                .map(|q| q.unwrap().pair())
                .collect::<Vec<_>>();
            assert_eq!(
                values,
                [ratio(sx, 6), ratio(v, 216), ratio(c, 216), ratio(c, 216)]
            );
        }
    }
    Ok(())
}

#[test]
fn moments_bind_the_joint_outcomes() -> Result<()> {
    let n = 10i128.pow(30);
    let x = j!(["values", n, value(n - 1)]);
    let y = j!(["values", value(n - 1), n]);
    let ws = j!(["weights", 1, 1]);
    let a = j!(["values", ["div", 1, 2], ["div", 2, 3]]);
    let b = j!(["values", ["div", -2, 3], ["div", 1, 5]]);
    let ps = vec![
        j!({"where":["moments",ws,["covariance",x,y]],"ask":"unique"}),
        j!({"where":["moments",ws,["covariance",x,x]],"ask":"unique"}),
        j!({"where":["moments",["weights",["div",1,3],["div",2,3]],
            ["expectation",a],["variance",a],["covariance",a,b]],"ask":"all"}),
        j!({"where":["moments",ws,["variance",x]],"ask":"prove-le","bound":0}),
        j!({"where":["moments",["weights",0,1],["expectation",["values",["div",1,0],4]]],"ask":"one"}),
        j!({"where":["moments",ws,["expectation",["values",["div",1,0],4]]],"ask":"one"}),
        j!({"where":["moments",["weights"],["variance",["values"]]],"ask":"count"}),
        j!({"where":["moments",ws],"ask":"all"}),
    ];
    let bs = certify(ps.clone())?;
    assert_eq!(bs[0]["answer"], j!([-1, 4]));
    assert_eq!(bs[1]["answer"], j!([1, 4]));
    assert_eq!(bs[2]["answer"], j!([[11, 18], [1, 162], [13, 405]]));
    assert_eq!(bs[3]["refutation"], j!(["counterexample", [1, 4]]));
    assert_eq!(bs[4]["answer"], j!([4, 1]));
    assert_eq!(bs[5]["refutation"], j!(["empty"]));
    assert_eq!(bs[6]["answer"], 0);
    assert_eq!(bs[7]["answer"], j!([]));
    assert_eq!(compare(&ps[0], &ps[1], None)?["assignment"], j!([-1, 4]));
    for (i, key, v, only) in [
        (0, "answer", j!([1, 4]), Judgment::Validity),
        (2, "answer", j!([[11, 18], [1, 162]]), Judgment::Validity),
        (
            3,
            "refutation",
            j!(["counterexample", [1, 2]]),
            Judgment::Coherence,
        ),
        (
            5,
            "coverage",
            j!({"status":"inhabited","witness":[4,1]}),
            Judgment::Coverage,
        ),
    ] {
        let mut bad = bs[i].clone();
        bad[key] = v;
        let c = verify::prepare(&ps[i], bad, only, 0)?;
        reject_lean(&c.code, &c.targets);
    }
    // Changing the statistic while retaining its column breaks fidelity.
    let c = verify::prepare(&ps[2], bs[2].clone(), Judgment::Fidelity, 0)?;
    reject_lean(&c.code.replacen(".variance", ".expectation", 1), &c.targets);
    let mut bad = bs[2].clone();
    bad["fidelity"] =
        j!(bad["fidelity"]
            .as_str()
            .unwrap()
            .replacen("variance(", "expectation(", 1));
    assert!(verify::prepare(&ps[2], bad, Judgment::Fidelity, 0).is_err());
    Ok(())
}

#[test]
fn moment_column_limits() -> Result<()> {
    let column = |tag: &str, n: usize| {
        let mut v = vec![j!(tag)];
        v.extend(vec![j!(1); n]);
        V::Array(v)
    };
    let ws = column("weights", 64);
    let x = column("values", 64);
    let edge = j!({"where":["moments",ws,["covariance",x,x]],"ask":"unique"});
    assert_eq!(certify(vec![edge])?[0]["answer"], j!([0, 1]));
    for e in [
        j!(["moments"]),
        j!(["moments", column("weights", 65)]),
        j!(["moments", ws, ["variance", column("values", 63)]]),
        j!(["moments", ws, ["covariance", x, column("values", 65)]]),
        j!([
            "moments",
            ws,
            ["expectation", x],
            ["covariance", x, x],
            ["variance", x]
        ]),
        j!(["moments", ws, ["covariance", x]]),
        j!(["moments", ws, ["variance", ws]]),
        j!(["moments", ws, ["expectation", x, x]]),
        j!([
            "moments",
            ["weights", 1],
            ["variance", ["values", ["var", "x"]]]
        ]),
    ] {
        assert!(propose(&j!({"where":e,"ask":"one"})).is_err());
    }
    Ok(())
}

#[test]
fn regression_against_direct_residuals() -> Result<()> {
    // All 729 pairs of three-observation columns on {-1,0,1}.
    // Check both normal equations directly on four equiprobable tickets.
    let samples: Vec<[i64; 3]> = (0..27)
        .map(|n| [n % 3 - 1, n / 3 % 3 - 1, n / 9 - 1])
        .collect();
    let col = |[a, b, c]: [i64; 3]| j!(["values", a, b, c]);
    let ratio = |a: i64, b: i64| fractions::Fraction::new(Z::from(a), Z::from(b));
    let tickets = [0, 1, 1, 2];
    for &xs in &samples {
        for &ys in &samples {
            let e = j!([
                "regression",
                ["weights", ["div", 1, 2], 1, ["div", 1, 2]],
                col(xs),
                col(ys),
                ["slope"],
                ["intercept"],
                ["predict", xs[0]],
                ["residual", xs[0], ys[0]],
                ["mse"],
                ["rss"],
                ["rsquared"]
            ]);
            let out = regression::values(&e)?;
            let sum_y: i64 = tickets.iter().map(|&i| ys[i]).sum();
            let constant = xs.iter().all(|&x| x == xs[0]);
            let (a, b, d) = if constant {
                assert!(out[0].is_none());
                assert_eq!(out[1], if xs[0] == 0 { ratio(sum_y, 4) } else { None });
                (sum_y, 0, 4)
            } else {
                let (s, i) = (out[0].as_ref().unwrap(), out[1].as_ref().unwrap());
                let (p, q) = (s.0.to_i64().unwrap(), s.1.to_i64().unwrap());
                let (u, v) = (i.0.to_i64().unwrap(), i.1.to_i64().unwrap());
                (u * q, p * v, v * q)
            };
            let residual = |i: usize| ys[i] * d - a - b * xs[i];
            assert_eq!(tickets.iter().map(|&i| residual(i)).sum::<i64>(), 0);
            assert_eq!(tickets.iter().map(|&i| xs[i] * residual(i)).sum::<i64>(), 0);
            let error: i64 = tickets.iter().map(|&i| residual(i).pow(2)).sum();
            let total: i64 = tickets.iter().map(|&i| (4 * ys[i] - sum_y).pow(2)).sum();
            assert_eq!(out[2], ratio(a + b * xs[0], d));
            assert_eq!(out[3], ratio(residual(0), d));
            assert_eq!(out[4], ratio(error, 4 * d * d));
            assert_eq!(out[5], ratio(error, 2 * d * d));
            assert_eq!(out[6], ratio(total * d * d - 16 * error, total * d * d));
        }
    }
    Ok(())
}

#[test]
fn regression_certificates_and_rank_loss() -> Result<()> {
    let line =
        |x: V, q: V| j!({"where":["regression",["weights",1,3],x,["values",1,5],q],"ask":"unique"});
    let tied = j!(["values", 2, 2]);
    let ps = vec![
        line(tied.clone(), j!(["slope"])),
        line(tied.clone(), j!(["predict", 2])),
        line(tied.clone(), j!(["predict", 0])),
        line(tied, j!(["residual", 2, 1])),
        line(j!(["values", 0, 0]), j!(["intercept"])),
        j!({"where":["regression",["weights",1,2,1],["values",0,1,2],["values",0,0,3],
            ["slope"],["intercept"],["predict",1],["residual",1,0],["mse"],["rss"],["rsquared"]],"ask":"all"}),
        j!({"where":["regression",["weights",1,2,1],["values",0,1,2],["values",0,0,3],
            ["mse"]],"ask":"prove-le","bound":["div",1,2]}),
        j!({"where":["regression",["weights"],["values"],["values"],["mse"]],"ask":"count"}),
        j!({"where":["regression",["weights",0,0],["values",0,1],["values",2,3],["mse"]],"ask":"count"}),
        j!({"where":["regression",["weights",1,1],["values",0,1],["values",2,2],["rsquared"]],"ask":"count"}),
    ];
    let bs = certify(ps.clone())?;
    for i in [0, 2] {
        assert_eq!(bs[i]["refutation"], j!(["empty"]));
    }
    for i in [1, 4] {
        assert_eq!(bs[i]["answer"], j!([4, 1]));
    }
    assert_eq!(bs[3]["answer"], j!([-3, 1]));
    assert_eq!(
        bs[5]["answer"],
        j!([[3, 2], [3, 4], [-3, 4], [9, 16], [9, 4], [2, 3]])
    );
    assert_eq!(bs[6]["refutation"], j!(["counterexample", [9, 16]]));
    for b in &bs[7..] {
        assert_eq!(b["answer"], 0);
    }
    assert_eq!(compare(&ps[1], &ps[2], None)?["assignment"], j!([4, 1]));
    for (i, key, v, only) in [
        (
            0,
            "coverage",
            j!({"status":"inhabited","witness":[0,1]}),
            Judgment::Coverage,
        ),
        (3, "answer", j!([3, 1]), Judgment::Validity),
        (
            5,
            "answer",
            j!([[3, 2], [3, 4], [-3, 4], [9, 4], [2, 3]]),
            Judgment::Validity,
        ),
        (
            6,
            "refutation",
            j!(["counterexample", [9, 4]]),
            Judgment::Coherence,
        ),
    ] {
        let mut bad = bs[i].clone();
        bad[key] = v;
        let c = verify::prepare(&ps[i], bad, only, 0)?;
        reject_lean(&c.code, &c.targets);
    }
    let c = verify::prepare(&ps[5], bs[5].clone(), Judgment::Fidelity, 0)?;
    reject_lean(&c.code.replacen(".mse", ".rss", 1), &c.targets);
    let mut bad = bs[1].clone();
    bad["fidelity"] = j!(bad["fidelity"]
        .as_str()
        .unwrap()
        .replace("predict(2)", "predict(0)"));
    assert!(verify::prepare(&ps[1], bad, Judgment::Fidelity, 0).is_err());
    Ok(())
}

#[test]
fn regression_input_limits() -> Result<()> {
    let mut weights = vec![j!("weights")];
    let mut xs = vec![j!("values")];
    for i in 0..64 {
        weights.push(j!(1));
        xs.push(j!(i));
    }
    let p = j!({"where":["regression",weights,xs,xs,["slope"]],"ask":"unique"});
    assert_eq!(certify(vec![p])?[0]["answer"], j!([1, 1]));
    weights.push(j!(1));
    xs.push(j!(64));
    let w = j!(["weights", 1]);
    let x = j!(["values", 1]);
    for e in [
        j!(["regression", weights, xs, xs, ["slope"]]),
        j!(["regression", w, ["values"], x, ["slope"]]),
        j!(["regression", w, x, ["values", 1, 2], ["rss"]]),
        j!(["regression", w, x, w, ["mse"]]),
        j!(["regression", w, x, x, ["predict"]]),
        j!(["regression", w, x, x, ["predict", ["var", "x"]]]),
        j!(["regression", w, x, x, ["residual", 1]]),
        j!(["regression", w, x, x, ["intercept", 0]]),
        j!(["regression", w, x, x, ["correlation"]]),
    ] {
        assert!(propose(&j!({"where":e,"ask":"one"})).is_err());
    }
    Ok(())
}

// The same data as a design with one predictor. Slope is coefficient 1.
fn as_design(e: &V) -> V {
    let mut d = e.as_array().unwrap().clone();
    d[2] = j!(["predictors", d[2]]);
    for q in &mut d[4..] {
        if q[0] == "slope" {
            *q = j!(["coefficient", 1]);
        }
    }
    V::Array(d)
}

#[test]
fn design_with_one_predictor_matches_the_line() -> Result<()> {
    let samples: Vec<[i64; 3]> = (0..27)
        .map(|n| [n % 3 - 1, n / 3 % 3 - 1, n / 9 - 1])
        .collect();
    let col = |[a, b, c]: [i64; 3]| j!(["values", a, b, c]);
    for &xs in &samples {
        for &ys in &samples {
            let e = j!([
                "regression",
                ["weights", ["div", 1, 2], 1, ["div", 1, 2]],
                col(xs),
                col(ys),
                ["slope"],
                ["intercept"],
                ["predict", xs[0]],
                ["predict", ["div", 1, 2]],
                ["residual", xs[0], ys[0]],
                ["mse"],
                ["rss"],
                ["rsquared"]
            ]);
            assert_eq!(regression::values(&as_design(&e))?, regression::values(&e)?);
        }
    }
    // Every published question keeps its answer in the design form.
    let suites: V = serde_json::from_str(&fs::read_to_string("standard/benchmarks.json")?)?;
    let mut count = 0;
    for s in array(&suites)? {
        if s["family"] != "statistics-regression" {
            continue;
        }
        for p in family::expand(&s["template"])? {
            // A question that already lists its predictors is a design.
            if p["where"][2][0] == "predictors" {
                continue;
            }
            let mut q = p.clone();
            q["where"] = as_design(&p["where"]);
            assert_eq!(
                propose(&q)?["answer"],
                propose(&p)?["answer"],
                "{}",
                s["id"]
            );
            count += 1;
        }
    }
    assert!(count > 0);
    Ok(())
}

#[test]
fn design_against_direct_normal_equations() -> Result<()> {
    // Three weighted rows on {-1,0,1} and a fourth row of weight zero whose
    // measurements are undefined. Rank and null vectors come from integer
    // cross products, not elimination.
    type F = fractions::Fraction;
    let ratio = |a: i64, b: i64| F::new(Z::from(a), Z::from(b)).unwrap();
    let int = |a: i64| ratio(a, 1);
    let add = |a: &F, b: &F| F::new(&a.0 * &b.1 + &b.0 * &a.1, &a.1 * &b.1).unwrap();
    let mul = |a: &F, b: &F| F::new(&a.0 * &b.0, &a.1 * &b.1).unwrap();
    let neg = |a: &F| F::new(-&a.0, a.1.clone()).unwrap();
    let cross = |a: [i64; 3], b: [i64; 3]| {
        [
            a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0],
        ]
    };
    let dot = |a: [i64; 3], b: [i64; 3]| a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
    let samples: Vec<[i64; 3]> = (0..27)
        .map(|n| [n % 3 - 1, n / 3 % 3 - 1, n / 9 - 1])
        .collect();
    let weights = [1, 2, 1];
    let undefined = j!(["div", 1, 0]);
    let col = |v: [i64; 3]| j!(["values", v[0], v[1], v[2], undefined]);
    let mut checked = 0;
    for (a, &x1) in samples.iter().enumerate() {
        for &x2 in &samples[a..] {
            for &ys in samples.iter().step_by(4) {
                let rows: Vec<[i64; 3]> = (0..3).map(|i| [1, x1[i], x2[i]]).collect();
                let point = [1, 1, -1];
                let mut queries = vec![
                    j!(["intercept"]),
                    j!(["coefficient", 1]),
                    j!(["coefficient", 2]),
                    j!(["predict", 1, -1]),
                ];
                for r in &rows {
                    queries.push(j!(["predict", r[1], r[2]]));
                }
                queries.push(j!(["residual", rows[0][1], rows[0][2], 5]));
                queries.extend([j!(["mse"]), j!(["rss"]), j!(["rsquared"])]);
                let mut e = vec![
                    j!("regression"),
                    j!(["weights", 1, 2, 1, 0]),
                    j!(["predictors", col(x1), col(x2)]),
                    col(ys),
                ];
                e.extend(queries);
                let out = regression::values(&V::Array(e))?;
                // Null vectors of the weighted rows decide identification.
                let mut null = vec![];
                let det = dot(rows[0], cross(rows[1], rows[2]));
                let pairs = [(0, 1), (0, 2), (1, 2)];
                let independent = pairs
                    .iter()
                    .map(|&(i, j)| cross(rows[i], rows[j]))
                    .find(|c| *c != [0, 0, 0]);
                if det == 0 {
                    match independent {
                        Some(c) => null.push(c),
                        None => {
                            let r = rows[0];
                            null.push([-r[1], 1, 0]);
                            null.push([-r[2], 0, 1]);
                        }
                    }
                }
                let fixed = |g: [i64; 3]| null.iter().all(|&v| dot(g, v) == 0);
                for (j, o) in out[..3].iter().enumerate() {
                    let mut g = [0; 3];
                    g[j] = 1;
                    assert_eq!(o.is_some(), fixed(g), "{x1:?} {x2:?} {j}");
                }
                assert_eq!(out[3].is_some(), fixed(point));
                // Fitted values: weighted residuals are orthogonal to every
                // column, and fitted values obey the dependencies of rows.
                let fitted: Vec<F> = out[4..7].iter().map(|o| o.clone().unwrap()).collect();
                let residual: Vec<F> = (0..3).map(|i| add(&int(ys[i]), &neg(&fitted[i]))).collect();
                let columns: Vec<[i64; 3]> = (0..3)
                    .map(|l| [rows[0][l], rows[1][l], rows[2][l]])
                    .collect();
                for c in &columns {
                    let s = (0..3).fold(int(0), |s, i| {
                        add(&s, &mul(&int(weights[i] * c[i]), &residual[i]))
                    });
                    assert_eq!(s, int(0));
                }
                let mut left = vec![];
                if det == 0 {
                    match [(0, 1), (0, 2), (1, 2)]
                        .iter()
                        .map(|&(i, j)| cross(columns[i], columns[j]))
                        .find(|c| *c != [0, 0, 0])
                    {
                        Some(c) => left.push(c),
                        None => {
                            left.push([1, -1, 0]);
                            left.push([1, 0, -1]);
                        }
                    }
                }
                for c in left {
                    let s = (0..3).fold(int(0), |s, i| add(&s, &mul(&int(c[i]), &fitted[i])));
                    assert_eq!(s, int(0));
                }
                if det != 0 {
                    let b: Vec<F> = out[..3].iter().map(|o| o.clone().unwrap()).collect();
                    for (i, r) in rows.iter().enumerate() {
                        let p = (0..3).fold(int(0), |s, l| add(&s, &mul(&int(r[l]), &b[l])));
                        assert_eq!(p, fitted[i]);
                    }
                }
                assert_eq!(out[7], Some(add(&int(5), &neg(&fitted[0]))));
                let rss = (0..3).fold(int(0), |s, i| {
                    add(&s, &mul(&int(weights[i]), &mul(&residual[i], &residual[i])))
                });
                assert_eq!(out[8], Some(mul(&rss, &ratio(1, 4))));
                assert_eq!(out[9], Some(rss.clone()));
                let mean = ratio(ys[0] + 2 * ys[1] + ys[2], 4);
                let spread = (0..3).fold(int(0), |s, i| {
                    let d = add(&int(ys[i]), &neg(&mean));
                    add(&s, &mul(&int(weights[i]), &mul(&d, &d)))
                });
                let expected = (!spread.0.is_zero()).then(|| {
                    add(
                        &int(1),
                        &neg(&F::new(&rss.0 * &spread.1, &rss.1 * &spread.0).unwrap()),
                    )
                });
                assert_eq!(out[10], expected);
                checked += 1;
            }
        }
    }
    assert!(checked > 2000);
    Ok(())
}

#[test]
fn design_certificates_and_rank_loss() -> Result<()> {
    let design = |cols: V, ys: V, qs: Vec<V>, ask: &str| {
        let mut e = vec![j!("regression"), j!(["weights", 1, 1, 1, 1]), cols, ys];
        e.extend(qs);
        j!({"where":e,"ask":ask})
    };
    let tilted = j!(["predictors", ["values", 0, 1, 2, 3], ["values", 0, 1, 0, 1]]);
    // The second predictor doubles the first, so only their sum b1 + 2 b2
    // is fixed, along with the intercept and fitted values.
    let doubled = j!(["predictors", ["values", 0, 1, 2, 3], ["values", 0, 2, 4, 6]]);
    let ys = j!(["values", 1, 3, 4, 7]);
    let ps = vec![
        design(
            tilted.clone(),
            ys.clone(),
            vec![
                j!(["intercept"]),
                j!(["coefficient", 1]),
                j!(["coefficient", 2]),
                j!(["predict", 1, 1]),
                j!(["residual", 0, 0, 1]),
                j!(["mse"]),
                j!(["rss"]),
                j!(["rsquared"]),
            ],
            "all",
        ),
        design(
            doubled.clone(),
            ys.clone(),
            vec![j!(["coefficient", 1])],
            "unique",
        ),
        design(
            doubled.clone(),
            ys.clone(),
            vec![j!(["predict", 1, 2])],
            "unique",
        ),
        design(
            doubled.clone(),
            ys.clone(),
            vec![j!(["predict", 1, 1])],
            "unique",
        ),
        design(
            doubled,
            ys.clone(),
            vec![j!(["intercept"]), j!(["mse"])],
            "all",
        ),
        design(tilted.clone(), ys.clone(), vec![j!(["mse"])], "prove-le"),
        j!({"where":["regression",["weights",1,0,1,1],
            ["predictors",["values",0,["div",1,0],2,3],["values",1,2,0,1]],
            ["values",1,["div",1,0],4,7],["coefficient",2],["rss"]],"ask":"all"}),
        j!({"where":["regression",["weights",1,-1],["predictors",["values",0,1]],
            ["values",2,3],["mse"]],"ask":"count"}),
        design(
            tilted,
            j!(["values", 2, 2, 2, 2]),
            vec![j!(["rsquared"])],
            "count",
        ),
    ];
    let mut ps = ps;
    ps[5]["bound"] = j!(["div", 1, 32]);
    let bs = certify(ps.clone())?;
    assert_eq!(
        bs[0]["answer"],
        j!([[7, 4], [3, 4], [13, 4], [1, 16], [1, 4], [74, 75]])
    );
    assert_eq!(bs[1]["refutation"], j!(["empty"]));
    assert_eq!(bs[2]["answer"], j!([14, 5]));
    assert_eq!(bs[3]["refutation"], j!(["empty"]));
    assert_eq!(bs[4]["answer"], j!([[9, 10], [7, 40]]));
    assert_eq!(bs[5]["refutation"], j!(["counterexample", [1, 16]]));
    assert_eq!(bs[6]["answer"], j!([[1, 1], [0, 1]]));
    for b in &bs[7..] {
        assert_eq!(b["answer"], 0);
    }
    assert_eq!(compare(&ps[2], &ps[3], None)?["assignment"], j!([14, 5]));
    for (i, key, v, only) in [
        (
            1,
            "coverage",
            j!({"status":"inhabited","witness":[0,1]}),
            Judgment::Coverage,
        ),
        (2, "answer", j!([3, 1]), Judgment::Validity),
        (
            0,
            "answer",
            j!([[7, 4], [3, 4], [13, 4], [1, 16], [74, 75]]),
            Judgment::Validity,
        ),
        (
            5,
            "refutation",
            j!(["counterexample", [1, 4]]),
            Judgment::Coherence,
        ),
    ] {
        let mut bad = bs[i].clone();
        bad[key] = v;
        let c = verify::prepare(&ps[i], bad, only, 0)?;
        reject_lean(&c.code, &c.targets);
    }
    let c = verify::prepare(&ps[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    reject_lean(&c.code.replacen(".mse", ".rss", 1), &c.targets);
    let mut bad = bs[2].clone();
    bad["fidelity"] = j!(bad["fidelity"]
        .as_str()
        .unwrap()
        .replace("predict(1, 2)", "predict(1, 1)"));
    assert!(verify::prepare(&ps[2], bad, Judgment::Fidelity, 0).is_err());
    Ok(())
}

#[test]
fn design_input_limits() -> Result<()> {
    let row = |n: usize| {
        j!(["values"]
            .into_iter()
            .map(V::from)
            .chain((0..n).map(|i| j!(i)))
            .collect::<Vec<_>>())
    };
    let ones = |n: usize| {
        j!(["weights"]
            .into_iter()
            .map(V::from)
            .chain((0..n).map(|_| j!(1)))
            .collect::<Vec<_>>())
    };
    let many = |k: usize| {
        let cols: Vec<V> = (0..k)
            .map(|j| {
                j!(["values"]
                    .into_iter()
                    .map(V::from)
                    .chain((0..10).map(|i| j!((i * (j + 2)) % 7)))
                    .collect::<Vec<_>>())
            })
            .collect();
        let mut p = vec![j!("predictors")];
        p.extend(cols);
        j!({"where":["regression",ones(10),p,row(10),["mse"]],"ask":"one"})
    };
    assert!(propose(&many(8)).is_ok());
    assert!(propose(&many(9)).is_err());
    let p = j!({"where":["regression",ones(64),["predictors",row(64)],row(64),["coefficient",1]],"ask":"unique"});
    assert_eq!(certify(vec![p])?[0]["answer"], j!([1, 1]));
    let w = j!(["weights", 1, 1]);
    let x = j!(["values", 1, 2]);
    let two = j!(["predictors", x, x]);
    for e in [
        j!([
            "regression",
            ones(65),
            ["predictors", row(65)],
            row(65),
            ["mse"]
        ]),
        j!(["regression", w, ["predictors"], x, ["mse"]]),
        j!(["regression", w, ["predictors", ["values", 1]], x, ["mse"]]),
        j!([
            "regression",
            w,
            ["predictors", ["weights", 1, 2]],
            x,
            ["mse"]
        ]),
        j!(["regression", w, two, w, ["mse"]]),
        j!(["regression", w, two, x, ["slope"]]),
        j!(["regression", w, two, x, ["coefficient", 0]]),
        j!(["regression", w, two, x, ["coefficient", 3]]),
        j!(["regression", w, two, x, ["coefficient", ["var", "x"]]]),
        j!(["regression", w, two, x, ["predict", 1]]),
        j!(["regression", w, two, x, ["predict", 1, ["var", "x"]]]),
        j!(["regression", w, two, x, ["residual", 1, 2]]),
        j!(["regression", w, two, x, ["intercept", 0]]),
        j!(["regression", w, two, x, ["correlation"]]),
    ] {
        assert!(propose(&j!({"where":e,"ask":"one"})).is_err(), "{e}");
    }
    Ok(())
}

// The same proportion in a fresh unknown u, observing u.
fn as_problem(e: &V) -> V {
    fn rename(v: &V) -> V {
        match v {
            V::Array(xs) if xs.len() == 2 && xs[0] == "var" && xs[1] == "x" => j!(["var", "u"]),
            V::Array(xs) => V::Array(xs.iter().map(rename).collect()),
            v => v.clone(),
        }
    }
    j!(["ratios", rename(&e[1]), ["observe", ["var", "u"]]])
}

#[test]
fn proportions_in_one_unknown_match_the_formula() -> Result<()> {
    let suites: V = serde_json::from_str(&fs::read_to_string("standard/benchmarks.json")?)?;
    let mut count = 0;
    for s in array(&suites)? {
        if s["family"] != "rational-ratios" {
            continue;
        }
        for p in family::expand(&s["template"])? {
            // A question that already observes a quantity has no one-unknown form.
            if array(&p["where"])?.len() > 2 {
                continue;
            }
            let mut q = p.clone();
            q["where"] = as_problem(&p["where"]);
            let (a, b) = (propose(&q)?, propose(&p)?);
            for key in ["answer", "refutation"] {
                assert_eq!(a.get(key), b.get(key), "{p}");
            }
            count += 1;
        }
    }
    assert_eq!(count, 91);
    // Every quotient of two affine quantities over a small grid, alone and
    // combined with its neighbour.
    let values = [j!(-1), j!(0), j!(2), j!(["div", 1, 0])];
    let x = j!(["var", "x"]);
    let mut atoms = vec![];
    for (i, a) in values.iter().enumerate() {
        for b in &values[..3] {
            for c in &values {
                for d in &values[..3] {
                    let rate = [j!(1), j!(0), j!(["div", 1, 2])][i % 3].clone();
                    let num = j!(["add", ["mul", a, x], b]);
                    let den = j!(["add", ["mul", c, x], d]);
                    atoms.push(j!(["eq", ["div", num, den], rate]));
                }
            }
        }
    }
    let mut trees = atoms.clone();
    for w in atoms.windows(2).step_by(3) {
        trees.push(j!(["and", w[0], w[1]]));
        trees.push(j!(["or", w[0], w[1]]));
    }
    for tree in trees {
        let e = j!(["ratios", tree]);
        assert_eq!(
            ratios::solve(&as_problem(&e))?.listing(),
            ratios::solve(&e)?.listing(),
            "{e}"
        );
    }
    Ok(())
}

// Decide membership without the candidate's analysis: solve the fibre of
// the observation, then test denominators on a grid of the fibre's
// parameters. A product of k nonzero affine functions cannot vanish on a
// grid with k + 1 values per parameter.
fn fibre_member(e: &V, z: &fractions::Fraction) -> Result<bool> {
    use fractions::Fraction;
    let q = |n: Z, d: Z| Fraction::new(n, d).unwrap();
    let add = |a: &Fraction, b: &Fraction| q(&a.0 * &b.1 + &b.0 * &a.1, &a.1 * &b.1);
    let mul = |a: &Fraction, b: &Fraction| q(&a.0 * &b.0, &a.1 * &b.1);
    let sub = |a: &Fraction, b: &Fraction| add(a, &Fraction(-&b.0, b.1.clone()));
    let int = |k: usize| Fraction(Z::from(k), Z::one());
    let names = ratios::unknowns(e)?;
    let n = names.len();
    fn dnf(e: &V) -> Vec<Vec<V>> {
        match (e[0].as_str(), &e[1], &e[2]) {
            (Some("and"), p, r) => {
                let (l, r) = (dnf(p), dnf(r));
                l.iter()
                    .flat_map(|a| r.iter().map(move |b| [a.clone(), b.clone()].concat()))
                    .collect()
            }
            (Some("or"), p, r) => [dnf(p), dnf(r)].concat(),
            _ => vec![vec![e.clone()]],
        }
    }
    let Some(o) = ratios::affine(&e[2][1], &names)?.numeric()? else {
        return Ok(false);
    };
    'branch: for branch in dnf(&e[1]) {
        // Rows c·v = r, and denominators d·v + d₀.
        let mut rows = vec![(o[..n].to_vec(), sub(z, &o[n]))];
        let mut poles = vec![];
        for atom in &branch {
            let num = ratios::affine(&atom[1][1], &names)?.numeric()?;
            let den = ratios::affine(&atom[1][2], &names)?.numeric()?;
            let (Some(a), Some(c), Some(r)) = (num, den, fractions::eval(&atom[2])?) else {
                continue 'branch;
            };
            let coeffs = (0..n).map(|i| sub(&a[i], &mul(&r, &c[i]))).collect();
            rows.push((coeffs, sub(&mul(&r, &c[n]), &a[n])));
            poles.push(c);
        }
        // Forward elimination with the leftmost nonzero pivot per row.
        let mut pivots: Vec<(usize, Vec<Fraction>, Fraction)> = vec![];
        for (mut c, mut r) in rows {
            for (j, pc, pr) in &pivots {
                let k = c[*j].clone();
                if !k.0.is_zero() {
                    c = c.iter().zip(pc).map(|(x, y)| sub(x, &mul(&k, y))).collect();
                    r = sub(&r, &mul(&k, pr));
                }
            }
            match c.iter().position(|x| !x.0.is_zero()) {
                None if r.0.is_zero() => (),
                None => continue 'branch,
                Some(j) => {
                    let inv = q(c[j].1.clone(), c[j].0.clone());
                    let c: Vec<_> = c.iter().map(|x| mul(x, &inv)).collect();
                    let r = mul(&r, &inv);
                    for (_, pc, pr) in &mut pivots {
                        let k = pc[j].clone();
                        if !k.0.is_zero() {
                            *pc = pc
                                .iter()
                                .zip(&c)
                                .map(|(x, y)| sub(x, &mul(&k, y)))
                                .collect();
                            *pr = sub(pr, &mul(&k, &r));
                        }
                    }
                    pivots.push((j, c, r));
                }
            }
        }
        let free: Vec<usize> = (0..n)
            .filter(|j| pivots.iter().all(|p| p.0 != *j))
            .collect();
        let size = poles.len() + 1;
        let total = size.pow(free.len() as u32);
        for code in 0..total {
            let mut v = vec![Fraction(Z::zero(), Z::one()); n];
            for (i, j) in free.iter().enumerate() {
                v[*j] = int(code / size.pow(i as u32) % size);
            }
            for (j, c, r) in &pivots {
                let rest = free.iter().fold(Fraction(Z::zero(), Z::one()), |s, k| {
                    add(&s, &mul(&c[*k], &v[*k]))
                });
                v[*j] = sub(r, &rest);
            }
            let value =
                |p: &[Fraction]| (0..n).fold(p[n].clone(), |s, i| add(&s, &mul(&p[i], &v[i])));
            if poles.iter().all(|p| !value(p).0.is_zero()) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

#[test]
fn proportions_against_sampled_fibres() -> Result<()> {
    let mut seed: u64 = 7;
    let mut next = |k: u64| {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (seed >> 33) % k
    };
    let names = ["a", "b", "c"];
    let mut shapes = [0; 4];
    for round in 0..400 {
        let n = 2 + round % 2;
        let quantity = |next: &mut dyn FnMut(u64) -> u64| {
            let mut terms = vec![j!("add")];
            for v in &names[..n] {
                let k = next(5) as i64 - 2;
                if k != 0 {
                    terms.push(j!(["mul", k, ["var", v]]));
                }
            }
            terms.push(if next(17) == 0 {
                j!(["div", 1, 0])
            } else {
                j!(next(5) as i64 - 2)
            });
            if terms.len() == 2 {
                terms.pop().unwrap()
            } else {
                V::Array(terms)
            }
        };
        let rates = [j!(0), j!(1), j!(2), j!(-1), j!(["div", 1, 2])];
        let atom = |next: &mut dyn FnMut(u64) -> u64| {
            j!([
                "eq",
                ["div", quantity(next), quantity(next)],
                rates[next(5) as usize]
            ])
        };
        let tree = match next(4) {
            0 => atom(&mut next),
            1 => j!(["and", atom(&mut next), atom(&mut next)]),
            2 => j!(["or", atom(&mut next), atom(&mut next)]),
            _ => j!([
                "and",
                ["or", atom(&mut next), atom(&mut next)],
                atom(&mut next)
            ]),
        };
        let e = j!(["ratios", tree, ["observe", quantity(&mut next)]]);
        let space = ratios::solve(&e)?;
        let mut zs: Vec<_> = space.points.iter().cloned().collect();
        for k in -8i64..=8 {
            zs.push(fractions::Fraction::new(Z::from(k), Z::from(2)).unwrap());
        }
        zs.push(fractions::Fraction(Z::from(1000), Z::one()));
        zs.push(fractions::Fraction(Z::from(-777), Z::from(5)));
        for z in &zs {
            assert_eq!(space.contains(z), fibre_member(&e, z)?, "{e} at {z:?}");
        }
        shapes[usize::from(space.outside) * 2 + usize::from(!space.points.is_empty())] += 1;
    }
    // Empty, finite, every rational and cofinite with exceptions all occur.
    assert!(shapes.iter().all(|k| *k >= 10), "{shapes:?}");
    Ok(())
}

#[test]
fn proportion_certificates_and_excluded_values() -> Result<()> {
    let v = |name: &str| j!(["var", name]);
    let (a, b, c) = (v("a"), v("b"), v("c"));
    let ratio = |num: V, den: V, rate: V| j!(["eq", ["div", num, den], rate]);
    let problem = |tree: V, q: V, ask: &str| j!({"where":["ratios",tree,["observe",q]],"ask":ask});
    let double = ratio(a.clone(), b.clone(), j!(2));
    let pair = j!([
        "and",
        ratio(j!(["add", a, b]), j!(1), j!(2)),
        ratio(j!(["sub", a, b]), j!(["add", a, b]), j!(0))
    ]);
    let pole = ratio(a.clone(), j!(["sub", a, b]), j!(3));
    let undefined = j!(["add", ["mul", ["div", 1, 0], a], b]);
    let choice = j!([
        "and",
        [
            "or",
            ratio(a.clone(), j!(1), j!(1)),
            ratio(a.clone(), j!(1), j!(3))
        ],
        ratio(b.clone(), a.clone(), j!(2))
    ]);
    let mut ps = vec![
        problem(double.clone(), j!(["add", a, b]), "all"),
        problem(double.clone(), j!(["sub", a, ["mul", 2, b]]), "unique"),
        problem(pair.clone(), j!(["add", a, ["mul", 3, b]]), "unique"),
        problem(pole.clone(), j!(["add", a, b, 1]), "all"),
        problem(ratio(a.clone(), b.clone(), j!(1)), j!(["add", a, c]), "all"),
        problem(
            j!([
                "and",
                ratio(j!(["add", a, b]), j!(1), j!(1)),
                ratio(j!(["add", a, b]), j!(1), j!(2))
            ]),
            a.clone(),
            "one",
        ),
        problem(
            j!([
                "and",
                ratio(j!(["add", a, b]), j!(1), j!(0)),
                ratio(a.clone(), j!(["add", a, b]), j!(0))
            ]),
            b.clone(),
            "count",
        ),
        problem(
            j!([
                "or",
                ratio(a.clone(), b.clone(), j!(1)),
                [
                    "and",
                    ratio(a.clone(), j!(1), j!(0)),
                    ratio(b.clone(), j!(1), j!(0))
                ]
            ]),
            a.clone(),
            "all",
        ),
        problem(
            j!([
                "or",
                ratio(undefined.clone(), j!(1), j!(1)),
                ratio(b.clone(), j!(1), j!(3))
            ]),
            b.clone(),
            "all",
        ),
        problem(
            j!([
                "or",
                ratio(undefined.clone(), j!(1), j!(1)),
                ratio(b.clone(), j!(1), j!(3))
            ]),
            undefined,
            "count",
        ),
        problem(pole.clone(), b.clone(), "prove-le"),
        problem(pair, a.clone(), "prove-le"),
        problem(choice.clone(), b.clone(), "min"),
        problem(choice.clone(), b.clone(), "max"),
        problem(choice, b.clone(), "classify"),
        problem(
            ratio(j!(["add", a, b]), j!(["sub", a, c]), j!(1)),
            j!(["add", ["sub", a, c], 2]),
            "all",
        ),
        problem(ratio(a.clone(), b.clone(), j!(1)), j!(["add", a, c]), "min"),
    ];
    ps[10]["bound"] = j!(5);
    ps[11]["bound"] = j!(2);
    let bs = certify(ps.clone())?;
    let pt = |n: i64, d: i64| j!([n, d]);
    assert_eq!(bs[0]["answer"], j!(["rationals-except", pt(0, 1)]));
    assert_eq!(bs[1]["answer"], pt(0, 1));
    assert_eq!(bs[2]["answer"], pt(4, 1));
    assert_eq!(bs[3]["answer"], j!(["rationals-except", pt(1, 1)]));
    assert_eq!(bs[4]["answer"], j!(["rationals-except"]));
    assert!(has(&bs[5], "refutation"));
    assert_eq!(bs[6]["answer"], 0);
    assert_eq!(bs[7]["answer"], j!(["rationals-except"]));
    assert_eq!(bs[8]["answer"], j!([pt(3, 1)]));
    assert_eq!(bs[9]["answer"], 0);
    assert_eq!(bs[10]["refutation"], j!(["counterexample", pt(6, 1)]));
    assert_eq!(bs[11]["answer"], true);
    assert_eq!(bs[12]["answer"], pt(2, 1));
    assert_eq!(bs[13]["answer"], pt(6, 1));
    assert_eq!(bs[14]["answer"], "boundedMany");
    assert_eq!(bs[15]["answer"], j!(["rationals-except", pt(2, 1)]));
    assert!(has(&bs[16], "refutation"));
    let mut constant = ps[1].clone();
    constant["ask"] = j!("all");
    assert_eq!(compare(&ps[0], &constant, None)?["assignment"], pt(0, 1));
    for (i, key, value, only) in [
        (1, "answer", pt(1, 1), Judgment::Validity),
        (3, "answer", j!(["rationals-except"]), Judgment::Validity),
        (
            10,
            "refutation",
            j!(["counterexample", pt(0, 1)]),
            Judgment::Coherence,
        ),
        (
            5,
            "coverage",
            j!({"status":"inhabited","witness":[1,1]}),
            Judgment::Coverage,
        ),
        (12, "answer", pt(6, 1), Judgment::Validity),
    ] {
        let mut bad = bs[i].clone();
        bad[key] = value;
        let c = verify::prepare(&ps[i], bad, only, 0)?;
        reject_lean(&c.code, &c.targets);
    }
    let c = verify::prepare(&ps[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    let tampered = c.code.replace(
        "def expr := (Proportion.Problem.mk 2",
        "def expr := (Proportion.Problem.mk 3",
    );
    assert_ne!(tampered, c.code);
    reject_lean(&tampered, &c.targets);
    let mut bad = bs[0].clone();
    bad["fidelity"] = j!(bad["fidelity"]
        .as_str()
        .unwrap()
        .replace("($a + $b)", "($a - $b)"));
    assert!(verify::prepare(&ps[0], bad, Judgment::Fidelity, 0).is_err());
    Ok(())
}

#[test]
fn proportion_input_limits() -> Result<()> {
    let sum = |k: usize| {
        let mut xs = vec![j!("add")];
        xs.extend(
            ["a", "b", "c", "d", "e", "f", "g"][..k]
                .iter()
                .map(|v| j!(["var", v])),
        );
        V::Array(xs)
    };
    let one = |tree: V| j!({"where":["ratios",tree,["observe",["var","a"]]],"ask":"one"});
    let atom = |q: V| j!(["eq", ["div", q, 1], 1]);
    assert!(propose(&one(atom(sum(6))))?.get("answer").is_some());
    assert!(propose(&one(atom(sum(7)))).is_err());
    let either = j!(["or", atom(j!(["var", "a"])), atom(j!(["var", "b"]))]);
    let mut wide = either.clone();
    for _ in 0..5 {
        wide = j!(["and", wide, either]);
    }
    assert!(propose(&one(wide.clone())).is_ok());
    assert!(propose(&one(j!(["or", wide, atom(j!(["var", "c"]))]))).is_err());
    let a = j!(["var", "a"]);
    for e in [
        j!(["ratios", atom(j!(["var", "x"])), ["observe", a]]),
        j!(["ratios", atom(j!(["mul", a, a])), ["observe", a]]),
        j!(["ratios", atom(j!(["div", 1, a])), ["observe", a]]),
        j!(["ratios", ["eq", ["div", a, 1], a], ["observe", a]]),
        j!(["ratios", atom(a.clone()), ["observe"]]),
        j!(["ratios", atom(a.clone()), ["observe", a, a]]),
        j!(["ratios", atom(a.clone()), ["observe", ["var", "Bad"]]]),
        j!(["ratios", atom(a.clone()), ["observe", ["var", "abcdefghi"]]]),
        j!(["ratios", atom(a.clone()), ["observe", ["add", a]]]),
        j!(["ratios", atom(a.clone()), ["values", a]]),
    ] {
        assert!(propose(&j!({"where":e,"ask":"one"})).is_err(), "{e}");
    }
    Ok(())
}

#[test]
#[ignore = "needs NIETSLOV, the path of a Nietslov executable"]
fn nietslov_reads_proportions_in_several_unknowns() -> Result<()> {
    let v = |name: &str| j!(["var", name]);
    let (a, b, c) = (v("a"), v("b"), v("c"));
    let ratio = |num: V, den: V, rate: V| j!(["eq", ["div", num, den], rate]);
    let trees = [
        ratio(a.clone(), b.clone(), j!(2)),
        j!([
            "and",
            ratio(j!(["add", a, b]), j!(1), j!(2)),
            ratio(j!(["sub", a, b]), j!(["add", a, b]), j!(0))
        ]),
        ratio(a.clone(), j!(["sub", a, b]), j!(3)),
        j!([
            "and",
            [
                "or",
                ratio(a.clone(), j!(1), j!(1)),
                ratio(a.clone(), j!(1), j!(3))
            ],
            ratio(b.clone(), a.clone(), j!(2))
        ]),
        j!([
            "and",
            ratio(j!(["add", a, b]), j!(1), j!(1)),
            ratio(j!(["add", a, b]), j!(1), j!(2))
        ]),
        j!([
            "or",
            ratio(j!(["add", ["mul", ["div", 1, 0], a], b]), j!(1), j!(1)),
            ratio(b.clone(), j!(1), j!(3))
        ]),
        j!([
            "and",
            ratio(j!(["add", a, b, c]), j!(1), j!(6)),
            [
                "and",
                ratio(j!(["sub", a, b]), j!(1), j!(1)),
                ratio(c.clone(), j!(1), j!(2))
            ]
        ]),
    ];
    let quantities = [
        a.clone(),
        j!(["add", a, b]),
        j!(["sub", b, ["mul", 2, a]]),
        b.clone(),
    ];
    let mut ps = vec![];
    for tree in &trees {
        for q in &quantities {
            for ask in ["all", "count", "one"] {
                ps.push(j!({"where":["ratios",tree,["observe",q]],"ask":ask}));
            }
        }
    }
    let solved = nietslov_agrees(&ps)?;
    eprintln!("Nietslov solves {solved} of {} proportions", ps.len());
    assert!(solved >= ps.len() / 2);
    Ok(())
}

// Questions of a suite in grid order, as the register expands them.
fn suite_questions(s: &V) -> Result<Vec<(V, &'static str, V)>> {
    fn substitute(v: &mut V, n: &V) {
        match v {
            V::String(x) if x == "$n" => *v = n.clone(),
            V::Array(xs) => xs.iter_mut().for_each(|x| substitute(x, n)),
            V::Object(o) => o.values_mut().for_each(|x| substitute(x, n)),
            _ => (),
        }
    }
    let f = &s["template"];
    let mut base = obj(f)?.clone();
    base.shift_remove("parameters");
    base.shift_remove("questions");
    let mut out = vec![];
    for (n, e) in array(&f["parameters"]["n"])?
        .iter()
        .zip(array(&s["expect"])?)
    {
        for q in array(&f["questions"])? {
            let mut p = base.clone();
            p.extend(obj(q)?.clone());
            let mut p = V::Object(p);
            substitute(&mut p, n);
            let role = match string(&q["ask"])? {
                "prove-le" => "prove",
                "one" => "one",
                "unique" => "unique",
                "all" => "all",
                "count" => "count",
                "min" => "min",
                "max" => "max",
                "classify" => "classify",
                other => bail!("unknown role {other}"),
            };
            out.push((p, role, e.clone()));
        }
    }
    Ok(out)
}

/// Certify every published proportion and regression question and compare
/// each outcome with the register. SUITES may name a file of further suites
/// in the format of standard/benchmarks.json.
#[test]
#[ignore = "certifies every published proportion and regression question"]
fn published_ratio_and_regression_suites_keep_their_results() -> Result<()> {
    let text = |path: &std::ffi::OsStr| -> Result<V> {
        Ok(serde_json::from_str(&fs::read_to_string(path)?)?)
    };
    let register = text("standard/results.json".as_ref())?;
    let mut suites: Vec<V> = array(&text("standard/benchmarks.json".as_ref())?)?
        .iter()
        .filter(|s| {
            matches!(
                s["family"].as_str(),
                Some("rational-ratios" | "statistics-regression")
            )
        })
        .cloned()
        .collect();
    let published = suites.len();
    if let Some(path) = std::env::var_os("SUITES") {
        suites.extend(array(&text(&path)?)?.iter().cloned());
    }
    let mut checked = 0;
    for (k, s) in suites.iter().enumerate() {
        let id = string(&s["id"])?;
        let questions = suite_questions(s)?;
        let bundles = certify(questions.iter().map(|q| q.0.clone()).collect())?;
        let mut rows = vec![];
        for ((p, role, e), b) in questions.iter().zip(&bundles) {
            let negative = has(b, "refutation");
            let count = &e["count"];
            ensure!(&b["problem"] == p, "{id}: certificate for another problem");
            ensure!(
                b["coverage"]["status"] == if count == 0 { "empty" } else { "inhabited" },
                "{id} {role}: coverage {}",
                b["coverage"]
            );
            ensure!(
                array(&e["refute"])?.contains(&j!(role)) == negative,
                "{id} {role}: {b}"
            );
            let shape = if count == 0 {
                "empty"
            } else if count == 1 {
                "singleton"
            } else if count == "infinite" {
                "unbounded"
            } else {
                "boundedMany"
            };
            match *role {
                "count" => ensure!(&b["answer"] == count, "{id}: count {}", b["answer"]),
                "classify" => ensure!(b["answer"] == shape, "{id}: shape {}", b["answer"]),
                _ => (),
            }
            rows.push(if negative { "refuted" } else { "answer" });
            checked += 1;
        }
        if k < published {
            let expected: Vec<&str> = array(&register["benchmarks"][id]["rows"])?
                .iter()
                .flat_map(|r| r.as_array().into_iter().flatten())
                .map(|v| v.as_str().unwrap_or_default())
                .collect();
            assert_eq!(rows, expected, "{id}");
            if s["tier"] == "core" {
                let r = family::prove(&s["template"], None, None)?;
                assert_eq!(r["scope"], "all integers", "{id}");
            }
        }
        println!("{id}: {} questions agree", questions.len());
    }
    assert!(checked > 0);
    Ok(())
}

/// Problems outside the published suites that the pinned Nietslov reads.
/// It may leave any of them unknown but must agree where it answers.
fn nietslov_agrees(problems: &[V]) -> Result<usize> {
    use std::io::{BufRead, BufReader, Write};
    use std::process::{Command, Stdio};
    let tool = std::env::var_os("NIETSLOV").context("set NIETSLOV to its executable")?;
    let mut agent = Command::new(&tool)
        .args(["agent", "--jsonl"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let mut input = agent.stdin.take().unwrap();
    let mut lines = BufReader::new(agent.stdout.take().unwrap()).lines();
    let mut request = |message: V| -> Result<V> {
        writeln!(input, "{message}")?;
        let line = lines.next().context("Nietslov closed its stream")??;
        let reply: V = serde_json::from_str(&line)?;
        ensure!(reply["ok"] == true, "Nietslov rejected a request: {reply}");
        Ok(reply["result"].clone())
    };
    let sorted = |v: &V| -> V {
        let mut xs = v.as_array().cloned().unwrap_or_default();
        xs.sort_by_key(V::to_string);
        V::Array(xs)
    };
    let mut solved = 0;
    for p in problems {
        let doc = manifest::manifest(p)?;
        request(j!({"operation":"compile_manifest","manifest":doc}))?;
        let found = request(j!({"operation":"manifest","manifest":doc}))?;
        if found["status"] == "unknown" {
            continue;
        }
        let replay = request(j!({"operation":"verify","verifier":"native","manifest":doc,
            "certificate":found["certificate"]}))?;
        ensure!(
            found["status"] == "found"
                && replay["valid"] == true
                && replay["binding"] == "against_input"
                && replay["answer"] == found["answer"],
            "unverified answer for {p}: {replay}"
        );
        let theirs = manifest::manifest_answer(p, &replay["answer"])?;
        let ours = propose(p)?;
        let ours = if has(&ours, "answer") {
            ours["answer"].clone()
        } else {
            V::Null
        };
        let agree = match p["ask"].as_str() {
            Some("all") => sorted(&theirs) == sorted(&ours),
            _ => theirs == ours,
        };
        ensure!(agree, "Nietslov answers {theirs}, Problema {ours} for {p}");
        solved += 1;
    }
    Ok(solved)
}

#[test]
#[ignore = "needs NIETSLOV, the path of a Nietslov executable"]
fn nietslov_reads_designs_with_several_predictors() -> Result<()> {
    let tilted = j!(["predictors", ["values", 0, 1, 2, 3], ["values", 0, 1, 0, 1]]);
    let doubled = j!(["predictors", ["values", 0, 1, 2, 3], ["values", 0, 2, 4, 6]]);
    let ys = j!(["values", 1, 3, 4, 7]);
    let ws = j!(["weights", 1, ["div", 1, 2], 1, 2]);
    let mut ps = vec![];
    for cols in [&tilted, &doubled] {
        for q in [
            j!(["intercept"]),
            j!(["coefficient", 1]),
            j!(["coefficient", 2]),
            j!(["predict", 1, 1]),
            j!(["predict", 1, 2]),
            j!(["predict", ["div", 1, 3], ["div", 2, 3]]),
            j!(["predict", 1, ["div", 1, 0]]),
            j!(["residual", 2, 4, ["div", 9, 2]]),
            j!(["mse"]),
            j!(["rss"]),
            j!(["rsquared"]),
        ] {
            for ask in ["all", "count"] {
                ps.push(j!({"where":["regression",ws,cols,ys,q],"ask":ask}));
            }
        }
        ps.push(j!({"where":["regression",ws,cols,ys,["mse"],["coefficient",1]],"ask":"all"}));
    }
    ps.push(j!({"where":["regression",["weights",1,0,1,1],
        ["predictors",["values",0,["div",1,0],2,3],["values",1,2,0,1]],
        ["values",1,["div",1,0],4,7],["coefficient",2]],"ask":"all"}));
    ps.push(j!({"where":["regression",["weights",1,1,1,1],tilted,["values",2,2,2,2],["rsquared"]],"ask":"all"}));
    ps.push(j!({"where":["regression",["weights",1,-1,1,1],tilted,ys,["mse"]],"ask":"all"}));
    let solved = nietslov_agrees(&ps)?;
    println!("Nietslov solves {solved} of {} design questions", ps.len());
    assert!(solved >= ps.len() / 2);
    Ok(())
}

#[test]
fn estimation_against_ordered_samples() -> Result<()> {
    // Enumerate four equally likely tickets instead of multiplying weights.
    let ratio = |a: i64, b: i64| fractions::Fraction::new(Z::from(a), Z::from(b));
    let tickets = [-2i64, 1, 1, 3];
    let design = j!([
        "sample",
        ["weights", ["div", 1, 2], 1, ["div", 1, 2]],
        ["values", -2, 1, 3]
    ]);
    for op in ["sum", "average", "product", "minimum", "maximum"] {
        for k in 1..=4 {
            let count = 4i64.pow(k);
            let d = if op == "average" { i64::from(k) } else { 1 };
            let mut rows = Vec::new();
            for mut i in 0..count {
                let v = (0..k).map(|_| {
                    let x = tickets[(i % 4) as usize];
                    i /= 4;
                    x
                });
                rows.push(match op {
                    "product" => v.product(),
                    "minimum" => v.min().unwrap(),
                    "maximum" => v.max().unwrap(),
                    _ => v.sum::<i64>(),
                });
            }
            rows.sort();
            let support: Set<_> = rows.iter().copied().collect();
            let sum: i64 = rows.iter().sum();
            for z in -2..=3 {
                let e = j!([
                    "estimation",
                    [op, k, design],
                    ["support"],
                    ["mass", z],
                    ["cdf", z],
                    ["expectation"],
                    ["variance"],
                    ["bias", z],
                    ["mse", z],
                    ["mae", z]
                ]);
                let mut expected: Vec<_> = support.iter().map(|&x| ratio(x, d)).collect();
                expected.extend([
                    ratio(rows.iter().filter(|&&x| x == z * d).count() as i64, count),
                    ratio(rows.iter().filter(|&&x| x <= z * d).count() as i64, count),
                    ratio(sum, count * d),
                    ratio(
                        rows.iter().map(|x| (x * count - sum).pow(2)).sum(),
                        count.pow(3) * d * d,
                    ),
                    ratio(sum - z * count * d, count * d),
                    ratio(rows.iter().map(|x| (x - z * d).pow(2)).sum(), count * d * d),
                    ratio(rows.iter().map(|x| (x - z * d).abs()).sum(), count * d),
                ]);
                assert_eq!(estimation::values(&e)?, expected, "{e}");
            }
        }
    }
    Ok(())
}

#[test]
fn estimation_certificates_and_multiplicity() -> Result<()> {
    let binary = j!(["sample", ["weights", 1, 1], ["values", 0, 1]]);
    let avg = j!(["average", 2, binary]);
    let query = |d: V, q: V| j!({"where":["estimation",d,q],"ask":"unique"});
    let ps = vec![
        query(avg.clone(), j!(["mass", ["div", 1, 2]])),
        query(avg.clone(), j!(["cdf", ["div", 1, 2]])),
        query(j!(["sum", 0, binary]), j!(["expectation"])),
        query(j!(["add", binary, binary]), j!(["mass", 1])),
        query(j!(["product", 3, binary]), j!(["expectation"])),
        query(
            j!(["mul", ["maximum", 2, binary], ["minimum", 2, binary]]),
            j!(["expectation"]),
        ),
        query(
            j!(["max", ["point", 1], ["min", binary, ["point", 0]]]),
            j!(["bias", 2]),
        ),
        query(j!(["sub", avg, avg]), j!(["variance"])),
        j!({"where":["estimation",avg,["support"]],"ask":"all"}),
        j!({"where":["estimation",avg,["mass",["div",1,2]]],"ask":"prove-le","bound":["div",1,3]}),
    ];
    let bs = certify(ps.clone())?;
    for (i, expected) in [
        (0, [1, 2]),
        (1, [3, 4]),
        (3, [1, 2]),
        (4, [1, 8]),
        (5, [3, 16]),
        (6, [-1, 1]),
        (7, [1, 4]),
    ] {
        assert_eq!(bs[i]["answer"], j!(expected));
    }
    assert_eq!(bs[2]["refutation"], j!(["empty"]));
    assert_eq!(bs[8]["answer"], j!([[0, 1], [1, 2], [1, 1]]));
    assert_eq!(bs[9]["refutation"], j!(["counterexample", [1, 2]]));
    assert_eq!(compare(&ps[0], &ps[1], None)?["field"], "rule");
    let mut bound = ps[9].clone();
    bound["bound"] = j!(1);
    assert_eq!(compare(&ps[9], &bound, None)?["field"], "claim");
    for (i, key, v, only) in [
        (
            2,
            "coverage",
            j!({"status":"inhabited","witness":[0,1]}),
            Judgment::Coverage,
        ),
        (0, "answer", j!([1, 3]), Judgment::Validity),
        (8, "answer", j!([[0, 1], [1, 1]]), Judgment::Validity),
        (
            9,
            "refutation",
            j!(["counterexample", [1, 1]]),
            Judgment::Coherence,
        ),
    ] {
        let mut bad = bs[i].clone();
        bad[key] = v;
        let c = verify::prepare(&ps[i], bad, only, 0)?;
        reject_lean(&c.code, &c.targets);
    }
    let c = verify::prepare(&ps[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    reject_lean(&c.code.replacen(".mass", ".cdf", 1), &c.targets);
    let mut bad = bs[0].clone();
    bad["fidelity"] = j!(bad["fidelity"]
        .as_str()
        .unwrap()
        .replace("average(2,", "average(3,"));
    assert!(verify::prepare(&ps[0], bad, Judgment::Fidelity, 0).is_err());
    Ok(())
}

#[test]
fn cumulative_extrema_share_preparation_and_charge_each_bucket() -> Result<()> {
    let mut weights = vec![j!("weights")];
    weights.extend(vec![j!(1); 64]);
    let mut values = vec![j!("values")];
    values.extend((0..64).map(value));
    let sample = j!(["sample", weights, values]);
    for (op, x) in [("minimum", 0), ("maximum", 63)] {
        let d = j!([op, 3, sample]);
        let mut work = limits::STATES - 64;
        let xs = estimation::table(&d, &mut work)?;
        assert_eq!(work, limits::STATES);
        assert_eq!(xs.len(), 64);
        assert_eq!(xs.values().sum::<Z>(), Z::from(64_u32.pow(3)));
        assert!(estimation::table(&d, &mut (limits::STATES - 63)).is_err());
        let p = j!({"where":["estimation",d,["mass",x]], "ask":"one"});
        assert_eq!(propose(&p)?["answer"], j!([12097, 262144]));
    }
    let f = j!({"parameters":{"n":[2,3]}, "where":["estimation",["maximum",3,
        ["sample",["weights",1,"$n"],["values",0,1]]],["mass",0]],
        "questions":[{"ask":"one"},{"ask":"all"}]});
    let domains = family::grid(&f, |_, m| Ok(m.rational.unwrap()))?;
    assert!(std::sync::Arc::ptr_eq(&domains[0], &domains[1]));
    assert!(!std::sync::Arc::ptr_eq(&domains[1], &domains[2]));
    assert_eq!(domains[0].values()?[0].pair(), j!([1, 27]));
    assert_eq!(domains[2].values()?[0].pair(), j!([1, 64]));
    Ok(())
}

#[test]
fn estimation_input_limits() -> Result<()> {
    let fair = j!(["sample", ["weights", 1, 1], ["values", 0, 1]]);
    let p = |d: V| j!({"where":["estimation",d,["support"]],"ask":"count"});
    assert_eq!(propose(&p(j!(["average", 63, fair])))?["answer"], 64);
    assert_eq!(propose(&p(j!(["maximum", 64, fair])))?["answer"], 2);
    let mut deep = fair.clone();
    for _ in 0..12 {
        deep = j!(["sum", 1, deep]);
    }
    for d in [
        deep,
        j!(["sum", 64, fair]),
        j!(["minimum", 65, fair]),
        j!(["average", -1, fair]),
        j!(["average", ["add", 1, 2], fair]),
        j!(["sum", 63, ["sum", 63, fair]]),
        j!(["sample", ["weights", 1], ["values", 1, 2]]),
        j!(["sample", ["values", 1], ["values", 1]]),
        j!(["point", ["var", "x"]]),
        j!(["median", 2, fair]),
        j!(["product", 64, ["product", 64, ["point", 8]]]),
    ] {
        assert!(propose(&p(d)).is_err());
    }
    for q in [
        j!(["support", 1]),
        j!(["mass"]),
        j!(["bias", 0, 1]),
        j!(["variance", 0]),
        j!(["unknown"]),
    ] {
        assert!(propose(&j!({"where":["estimation",fair,q],"ask":"one"})).is_err());
    }
    Ok(())
}

// Lean reads both texts of a question itself. Each forgery reaches Lean as it
// is, and Lean refuses it: no Rust check takes part.
#[test]
fn lean_refuses_forged_wording() -> Result<()> {
    let p = j!({"ask":"count","domains":{"x":{"range":[1,5]}},"where":["le",["var","x"],3]});
    let other = j!({"ask":"count","domains":{"x":{"range":[1,5]}},"where":["lt",["var","x"],3]});
    let (json, text) = (p.to_string(), language::wording(&p)?);
    let reference = reference::meaning(&p)?;
    let stated = |json: &str, text: &str| {
        let source = format!(
            "{}namespace Case0\n{reference}theorem stated : Stated Topic.domains {} {} reference := \
             by stated\nend Case0\n",
            replay::HEADER,
            reference::literal(json),
            reference::literal(text)
        );
        replay::check(&source, &["Case0.stated".into()])
    };
    stated(&json, &text)?;
    let forgeries = [
        // A changed number in one text, and in both.
        (json.replace(",3]", ",4]"), text.clone()),
        (json.replace(",3]", ",4]"), text.replace("<= 3", "<= 4")),
        // A swapped operator.
        (json.clone(), text.replace("<=", ">=")),
        // A wrong opening line.
        (
            json.clone(),
            text.replace(
                "Choose a named assignment.",
                "Choose an integer assignment.",
            ),
        ),
        // A different JSON object, and the same object spaced differently.
        (other.to_string(), text.clone()),
        (json.replacen('{', "{ ", 1), text.clone()),
    ];
    for (forged_json, forged_text) in forgeries {
        assert!(forged_json != json || forged_text != text);
        // Lean itself refuses: the kernel rejects an equation, or the tactic
        // finds no reading. Rust compares nothing here.
        let err = format!("{:#}", stated(&forged_json, &forged_text).unwrap_err());
        assert!(
            err.contains("Submission.lean") && err.contains("error"),
            "{err}"
        );
        assert!(
            ["(kernel)", "has no reading", "canonical form"]
                .iter()
                .any(|m| err.contains(m)),
            "{err}"
        );
    }
    Ok(())
}

// Rust names a topic only if the Lean dictionary has it, in the same order.
#[test]
fn rust_names_the_topics_of_the_lean_dictionary() -> Result<()> {
    let text = fs::read_to_string("Problema/Meaning.lean")?;
    let list = text
        .split("def dictionary : List Topic := [")
        .nth(1)
        .and_then(|s| s.split(']').next())
        .context("missing dictionary")?;
    let lean: Vec<&str> = list
        .split(',')
        .map(|s| s.trim().trim_start_matches('.'))
        .collect();
    assert_eq!(lean, reference::TOPICS);
    for (p, topic) in [
        (example("roots"), "integer"),
        (
            j!({"ask":"one","booleans":["a"],"where":["var","a"]}),
            "booleans",
        ),
        (
            j!({"ask":"one","where":["ratios",["eq",["div",["var","x"],2],1]]}),
            "ratio",
        ),
    ] {
        assert_eq!(reference::topic(&p), Some(topic));
    }
    Ok(())
}
