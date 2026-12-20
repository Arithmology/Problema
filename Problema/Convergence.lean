import Problema.Standard
import Problema.Summation

namespace Problema.Convergence

/-- Rational epsilon-N convergence, on the full infinite sequence. -/
def Tends (f : Nat → Rat) (x : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n ≥ N, (f n - x).abs < ε

private theorem abs_lt {x e : Rat} : x.abs < e ↔ -e < x ∧ x < e := by
  rcases (@Rat.le_total 0 x) with h|h
  · rw [Rat.abs_of_nonneg h]; grind
  · rw [Rat.abs_of_nonpos h]; grind

private theorem abs_mul (a b : Rat) : (a*b).abs = a.abs * b.abs := by
  rcases (@Rat.le_total 0 a) with ha|ha
  · rw [Rat.abs_of_nonneg ha]
    rcases (@Rat.le_total 0 b) with hb|hb
    · rw [Rat.abs_of_nonneg hb, Rat.abs_of_nonneg (Rat.mul_nonneg ha hb)]
    · have h := Rat.mul_le_mul_of_nonneg_left hb ha
      rw [Rat.mul_zero] at h
      rw [Rat.abs_of_nonpos hb, Rat.abs_of_nonpos h, Rat.mul_neg]
  · rw [← Rat.abs_neg (x := a * b), ← Rat.neg_mul]
    have hn : 0 ≤ -a := by grind
    rw [Rat.abs_of_nonpos ha]
    rcases (@Rat.le_total 0 b) with hb|hb
    · rw [Rat.abs_of_nonneg hb, Rat.abs_of_nonneg (Rat.mul_nonneg hn hb)]
    · have h := Rat.mul_le_mul_of_nonneg_left hb hn
      rw [Rat.mul_zero] at h
      rw [Rat.abs_of_nonpos hb, Rat.abs_of_nonpos h, Rat.mul_neg]

private theorem abs_pow (q : Rat) (n : Nat) : (q^n).abs = q.abs^n := by
  induction n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero, Rat.abs_of_nonneg (by decide : (0 : Rat) ≤ 1)]
  | succ n ih => rw [Rat.pow_succ, abs_mul, ih, Rat.pow_succ]

variable {f g : Nat → Rat} {x y : Rat}

theorem Tends.const (a : Rat) : Tends (fun _ => a) a :=
  fun _ h => ⟨0,fun _ _ => by rwa [Rat.sub_self, Rat.abs_zero]⟩

theorem Tends.shift (h : Tends f x) : Tends (fun n => f (n+1)) x := by
  intro ε he
  obtain ⟨N,hn⟩ := h ε he
  exact ⟨N,fun n h => hn (n+1) (by omega)⟩

theorem Tends.sub (hf : Tends f x) (hg : Tends g y) :
    Tends (fun n => f n - g n) (x-y) := by
  intro ε he
  have two : ε/2*2 = ε := Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0)
  have he' : 0 < ε/2 := by grind
  obtain ⟨N,hn⟩ := hf _ he'
  obtain ⟨M,hm⟩ := hg _ he'
  refine ⟨N+M, fun n h => abs_lt.mpr ?_⟩
  have := abs_lt.mp (hn n (by omega))
  have := abs_lt.mp (hm n (by omega))
  grind

theorem Tends.add (hf : Tends f x) (hg : Tends g y) :
    Tends (fun n => f n + g n) (x+y) := by
  have h := hf.sub ((Tends.const 0).sub hg)
  simpa only [Rat.sub_eq_add_neg, Rat.zero_add, Rat.neg_neg] using h

theorem Tends.scale (a : Rat) (hf : Tends f x) :
    Tends (fun n => a * f n) (a*x) := by
  by_cases ha : a = 0
  · simp only [ha,Rat.zero_mul]; exact .const 0
  intro ε he
  have pos := Rat.abs_pos_iff.mpr ha
  have ep : 0 < ε / a.abs := (Rat.lt_div_iff pos).mpr (by simpa using he)
  obtain ⟨N,h⟩ := hf _ ep
  refine ⟨N,fun n hn => ?_⟩
  rw [show a * f n - a*x = a * (f n - x) by grind, abs_mul]
  exact (Rat.lt_div_iff' pos).mp (h n hn)

theorem Tends.unique (hf : Tends f x) (hg : Tends f y) : x = y := by
  have h := hf.sub hg
  by_cases e : x-y = 0
  · grind
  obtain ⟨N,hN⟩ := h _ (Rat.abs_pos_iff.mpr e)
  have hn := hN N (Nat.le_refl _)
  dsimp only at hn
  rw [Rat.sub_self, Rat.sub_eq_add_neg, Rat.zero_add, Rat.abs_neg] at hn
  exact (Rat.lt_irrefl hn).elim

private theorem large (x : Rat) : ∃ N : Nat, ∀ n ≥ N, x < (n : Rat) := by
  refine ⟨x.floor.toNat + 1, fun n hn => ?_⟩
  exact (Rat.floor_lt_iff (x := (n : Int))).mp (by omega)

/-- A bound for slow decay that requires no logarithms. -/
theorem geometric_bound {r : Rat} (h : 0 ≤ r) (hr : r < 1) (n : Nat) :
    r^n * (1 + n*(1-r)) ≤ 1 := by
  induction n with
  | zero => simp [Rat.pow_zero]; grind
  | succ n ih =>
    have hd : 0 ≤ 1-r := by grind
    have hn := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hd
    have e := Rat.mul_le_mul_of_nonneg_right (show r ≤ 1 + n*(1-r) by grind) hd
    have step : r*(1 + ((n : Rat)+1)*(1-r)) ≤ 1 + n*(1-r) := by grind
    rw [Rat.pow_succ, Rat.natCast_add, Rat.natCast_ofNat, Rat.mul_assoc]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left step (Rat.pow_nonneg h)) ih

theorem geometric {q : Rat} (hq : q.abs < 1) : Tends (fun n => q^n) 0 := by
  intro ε he
  have hd : 0 < 1-q.abs := by grind
  obtain ⟨N,hn⟩ := large ((1/ε)/(1-q.abs))
  refine ⟨N,fun n h => ?_⟩
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, abs_pow]
  have h₁ := (Rat.div_lt_iff hd).mp (hn n h)
  have h₂ := (Rat.div_lt_iff' he).mp h₁
  have hb := geometric_bound Rat.abs_nonneg hq n
  apply Rat.lt_of_mul_lt_mul_right (c := 1 + n*(1-q.abs))
  · grind
  · have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt hd)
    grind

theorem reciprocal {b : Rat} (hb : 0 < b) (k : Nat) :
    Tends (fun n => 1 / (n+b)^(k+1)) 0 := by
  intro ε he
  obtain ⟨N,hn⟩ := large (1/ε)
  refine ⟨N+1,fun n h => ?_⟩
  have hn' := Rat.natCast_le_natCast.mpr (show 1 ≤ n by omega)
  rw [Rat.natCast_ofNat] at hn'
  have hp : 0 < (n : Rat)+b := by grind
  have hk : 1 ≤ ((n : Rat)+b)^k := by
    induction k with
    | zero => rw [Rat.pow_zero]; exact Rat.le_refl
    | succ k ih =>
      rw [Rat.pow_succ]
      have := Rat.mul_le_mul_of_nonneg_right ih (Rat.le_of_lt hp)
      grind
  have e := Rat.mul_le_mul_of_nonneg_right hk (Rat.le_of_lt hp)
  have he' := hn n (by omega)
  have hdiv : 0 < 1 / ((n : Rat)+b)^(k+1) :=
    (Rat.lt_div_iff (Rat.pow_pos hp)).mpr (by simp; grind)
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, Rat.abs_of_nonneg (Rat.le_of_lt hdiv),
    Rat.div_lt_iff (Rat.pow_pos hp), ← Rat.div_lt_iff' he, Rat.pow_succ]
  grind

/-- A signed geometric mode a q^n. -/
structure Mode where
  a : Rat
  q : Rat

def wave : List Mode → Nat → Rat
  | [], _ => 0
  | m::ms, n => m.a * m.q^n + wave ms n

def combine (m : Mode) : List Mode → List Mode
  | [] => [m]
  | t::ts => if m.q = t.q then ⟨m.a+t.a,t.q⟩::ts else t::combine m ts

def normalize (xs : List Mode) := xs.foldr combine []

private theorem combine_wave (m : Mode) (xs : List Mode) (n : Nat) :
    wave (combine m xs) n = m.a * m.q^n + wave xs n := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    rw [combine]
    split <;> simp only [wave] <;> grind

theorem normalize_wave (xs : List Mode) : wave (normalize xs) = wave xs := by
  induction xs with
  | nil => rfl
  | cons m ms ih =>
    funext n
    change wave (combine m (normalize ms)) n = _
    rw [combine_wave,ih,wave]

private theorem combine_ratios (m : Mode) (xs : List Mode) (q : Rat) :
    q ∈ (combine m xs).map Mode.q ↔ q = m.q ∨ q ∈ xs.map Mode.q := by
  induction xs with
  | nil => simp [combine]
  | cons t ts ih =>
    rw [combine]
    split <;> simp only [List.map_cons,List.mem_cons,ih] <;> grind

private theorem combine_nodup (m : Mode) (xs : List Mode) (h : (xs.map Mode.q).Nodup) :
    ((combine m xs).map Mode.q).Nodup := by
  induction xs with
  | nil => simp [combine]
  | cons t ts ih =>
    rw [combine]
    split
    · exact h
    · simp only [List.map_cons,List.nodup_cons,combine_ratios] at *
      grind

theorem normalize_nodup (xs : List Mode) : ((normalize xs).map Mode.q).Nodup := by
  induction xs with
  | nil => simp [normalize]
  | cons m ms ih => exact combine_nodup m _ ih

def Mode.decays (m : Mode) := m.a = 0 ∨ m.q.abs < 1

theorem mode_iff (m : Mode) : Tends (fun n => m.a*m.q^n) 0 ↔ m.decays := by
  constructor
  · intro h
    by_cases ha : m.a = 0
    · exact .inl ha
    right
    apply Classical.byContradiction
    intro hn
    obtain ⟨N,hN⟩ := h _ (Rat.abs_pos_iff.mpr ha)
    have h₁ : 1 ≤ m.q.abs ^ N := by
      clear hN
      induction N with
      | zero => rw [Rat.pow_zero]; exact Rat.le_refl
      | succ N ih =>
        rw [Rat.pow_succ]
        have := Rat.mul_le_mul_of_nonneg_right ih (Rat.abs_nonneg (x := m.q))
        grind
    have h₂ := Rat.mul_le_mul_of_nonneg_left h₁ (Rat.abs_nonneg (x := m.a))
    have h₃ := hN N (Nat.le_refl _)
    dsimp only at h₃
    rw [Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero,abs_mul,abs_pow] at h₃
    grind
  · rintro (ha|hq)
    · simp only [ha,Rat.zero_mul]; exact .const 0
    · simpa only [Rat.mul_zero] using (geometric hq).scale m.a

def Mode.shiftBy (r : Rat) (m : Mode) : Mode := ⟨m.a * (m.q-r),m.q⟩

theorem difference (r : Rat) (xs : List Mode) (n : Nat) :
    wave xs (n+1) - r * wave xs n = wave (xs.map (Mode.shiftBy r)) n := by
  induction xs with
  | nil => simp [wave]; grind
  | cons m ms ih =>
    rw [wave,wave,List.map_cons,wave,← ih, Mode.shiftBy, Rat.pow_succ]
    grind

theorem wave_zero {xs : List Mode} (h : ∀ m ∈ xs, m.decays) : Tends (wave xs) 0 := by
  induction xs with
  | nil => exact .const 0
  | cons m ms ih =>
    have e := ((mode_iff m).mpr (h m (by simp))).add (ih fun t ht => h t (by simp [ht]))
    rw [Rat.zero_add] at e
    exact e

/-- Applying the shift minus the leading ratio eliminates that mode and
    preserves the nonzero amplitudes of all modes with different ratios. -/
theorem wave_zero_iff (xs : List Mode) (hd : (xs.map Mode.q).Nodup) :
    Tends (wave xs) 0 ↔ ∀ m ∈ xs, m.decays := by
  refine ⟨?_,wave_zero⟩
  induction xs using WellFounded.induction (measure (fun xs : List Mode => xs.length)).wf with
  | _ xs ih =>
    intro h
    cases xs with
    | nil => simp
    | cons m ms =>
      rw [List.map_cons,List.nodup_cons] at hd
      have e := h.shift.sub (h.scale m.q)
      have step : Tends (wave (ms.map (Mode.shiftBy m.q))) 0 := by
        simp only [difference,Rat.mul_zero,Rat.sub_self] at e
        simpa only [List.map_cons,wave,Mode.shiftBy,Rat.sub_self,Rat.mul_zero,
          Rat.zero_mul,Rat.zero_add] using e
      have distinct : ((ms.map (Mode.shiftBy m.q)).map Mode.q).Nodup := by
        rw [List.map_map]; exact hd.2
      have rest : ∀ t ∈ ms, t.decays := by
        intro t ht
        have hne : t.q ≠ m.q := fun hq => hd.1 (List.mem_map.mpr ⟨t,ht,hq⟩)
        have h' := ih _ (by change (ms.map _).length < (m::ms).length; simp)
          distinct step _ (List.mem_map_of_mem ht)
        simp only [Mode.shiftBy,Mode.decays,Rat.mul_eq_zero] at h'
        unfold Mode.decays
        grind
      have lead := h.sub (wave_zero rest)
      simp only [wave,Rat.add_sub_cancel,Rat.sub_self] at lead
      exact List.forall_mem_cons.mpr ⟨(mode_iff m).mp lead,rest⟩

inductive Kind where | limit | series
  deriving DecidableEq

/-- Series convergence is convergence of ordinary partial sums, starting at index zero. -/
def Kind.observe : Kind → (Nat → Rat) → Nat → Rat
  | .limit, f, n => f n
  | .series, f, n => Summation.total n f

theorem Kind.add (k : Kind) (f g : Nat → Rat) :
    k.observe (fun n => f n + g n) = fun n => k.observe f n + k.observe g n := by
  cases k with
  | limit => rfl
  | series =>
    funext n
    simp only [observe]
    induction n with
    | zero => simp [Summation.total,Rat.add_zero]
    | succ n ih =>
      rw [Summation.extend,Summation.extend,Summation.extend,ih]; grind

def Mode.allowed (k : Kind) (m : Mode) : Bool :=
  decide (m.a = 0 ∨ m.q.abs < 1 ∨ (k = .limit ∧ m.q = 1))

def Mode.value (k : Kind) (m : Mode) : Rat :=
  match k with
  | .limit => if m.q = 1 then m.a else 0
  | .series => m.a / (1-m.q)

theorem partial_geometric (a q : Rat) (hq : q ≠ 1) (n : Nat) :
    Summation.total n (fun i => a*q^i) = a/(1-q) - (a/(1-q))*q^n := by
  induction n with
  | zero => rw [Rat.pow_zero, Rat.mul_one, Rat.sub_self]; rfl
  | succ n ih =>
    rw [Summation.extend, ih, Rat.pow_succ]
    have := Rat.div_mul_cancel (a := a) (show 1-q ≠ 0 by grind)
    grind

theorem mode_value (k : Kind) (m : Mode) (h : m.allowed k) :
    Tends (k.observe (fun n => m.a*m.q^n)) (m.value k) := by
  simp only [Mode.allowed,decide_eq_true_eq] at h
  cases k with
  | limit =>
    rw [Mode.value]
    split
    · rename_i hq
      have one (n : Nat) : (1 : Rat)^n = 1 := by
        induction n with
        | zero => rw [Rat.pow_zero]
        | succ n ih => rw [Rat.pow_succ, ih, Rat.mul_one]
      change Tends (fun n => m.a*m.q^n) m.a
      simp only [hq,one,Rat.mul_one]
      exact .const _
    · exact (mode_iff m).mpr (by unfold Mode.decays; grind)
  | series =>
    rcases h with ha|hq|⟨h,_⟩
    · have hz (n : Nat) : Summation.total n (fun _ => 0) = 0 := by
        induction n with
        | zero => rfl
        | succ n ih => rw [Summation.extend,ih,Rat.add_zero]
      have he : Kind.series.observe (fun n => m.a*m.q^n) = fun _ => 0 := by
        funext n; simp only [Kind.observe,ha,Rat.zero_mul,hz]
      rw [he,Mode.value,ha,Rat.div_def,Rat.zero_mul]
      exact .const _
    · have hne : m.q ≠ 1 := by
        intro e
        rw [e,Rat.abs_of_nonneg (by decide : (0 : Rat) ≤ 1)] at hq
        exact Rat.lt_irrefl hq
      have e : Kind.series.observe (fun n => m.a*m.q^n) =
          fun n => m.value .series - m.value .series*m.q^n :=
        funext (partial_geometric m.a m.q hne)
      rw [e]
      have h := (Tends.const (m.value .series)).sub ((geometric hq).scale (m.value .series))
      simpa only [Rat.mul_zero,Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero] using h
    · contradiction

/-- For distinct ratios the vanishing first difference is a complete test. -/
theorem necessary (k : Kind) (xs : List Mode) (hd : (xs.map Mode.q).Nodup)
    (h : Tends (k.observe (wave xs)) x) : xs.all (Mode.allowed k) := by
  have e := h.shift.sub h
  rw [Rat.sub_self] at e
  rw [List.all_eq_true]
  intro m hm
  simp only [Mode.allowed,decide_eq_true_eq]
  cases k with
  | series =>
    simp only [Kind.observe, Summation.extend] at e
    have eq (a b : Rat) : a+b-a=b := by grind
    simp only [eq] at e
    have := (wave_zero_iff xs hd).mp e m hm
    unfold Mode.decays at this
    grind
  | limit =>
    have diff (n : Nat) : wave xs (n+1) - wave xs n = wave (xs.map (Mode.shiftBy 1)) n := by
      simpa only [Rat.one_mul] using difference 1 xs n
    simp only [Kind.observe,diff] at e
    have hd' : ((xs.map (Mode.shiftBy 1)).map Mode.q).Nodup := by rw [List.map_map]; exact hd
    have h' := (wave_zero_iff _ hd').mp e _ (List.mem_map_of_mem hm)
    simp only [Mode.decays,Mode.shiftBy,Rat.mul_eq_zero] at h'
    grind

theorem sufficient (k : Kind) (xs : List Mode) (h : xs.all (Mode.allowed k)) :
    Tends (k.observe (wave xs)) (xs.map (Mode.value k)).sum := by
  induction xs with
  | nil =>
    have e : k.observe (wave []) = fun _ => 0 := by
      cases k with
      | limit => rfl
      | series =>
        funext n
        simp only [Kind.observe]
        induction n with
        | zero => rfl
        | succ n ih => rw [Summation.extend,ih,wave,Rat.add_zero]
    rw [e]; exact .const _
  | cons m ms ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    change Tends (k.observe (fun n => m.a*m.q^n + wave ms n)) _
    rw [Kind.add,List.map_cons,List.sum_cons]
    exact (mode_value k m h.1).add (ih h.2)

/-- The typed interface admits any additional sequence proved to tend to zero.
    The difference t(i) − t(i+1) supplies a telescoping summand. -/
structure Tail where
  term : Nat → Rat
  tends : Tends term 0

def Tail.sum : List Tail → Tail
  | [] => ⟨fun _ => 0, .const 0⟩
  | t::ts =>
    let s := sum ts
    ⟨fun n => t.term n + s.term n, by simpa only [Rat.add_zero] using t.tends.add s.tends⟩

def Tail.sequence (t : Tail) : Kind → Nat → Rat
  | .limit, n => t.term n
  | .series, n => t.term n - t.term (n+1)

def Tail.value (t : Tail) : Kind → Rat
  | .limit => 0
  | .series => t.term 0

theorem telescoping (t : Tail) (n : Nat) :
    Summation.total n (t.sequence .series) = t.term 0 - t.term n := by
  induction n with
  | zero => rw [Rat.sub_self]; rfl
  | succ n ih => rw [Summation.extend,ih,Tail.sequence]; grind

theorem Tail.correct (t : Tail) (k : Kind) :
    Tends (k.observe (t.sequence k)) (t.value k) := by
  cases k with
  | limit => exact t.tends
  | series =>
    have e : Kind.series.observe (t.sequence .series) = fun n => t.term 0 - t.term n :=
      funext (telescoping t)
    rw [e]
    simpa only [value,Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero] using
      (Tends.const (t.term 0)).sub t.tends

structure Query where
  kind : Kind
  modes : List Mode
  tail : Tail
  test : Bool

def Query.sequence (p : Query) : Nat → Rat :=
  p.kind.observe (fun n => wave p.modes n + p.tail.sequence p.kind n)

def Query.evaluate (p : Query) : Option Rat :=
  let xs := normalize p.modes
  if xs.all (Mode.allowed p.kind) then
    some ((xs.map (Mode.value p.kind)).sum + p.tail.value p.kind)
  else none

/-- This covers cancellation before testing for divergence, including
    alternating, growing, and constant modes. -/
theorem evaluation (p : Query) (x : Rat) : Tends p.sequence x ↔ p.evaluate = some x := by
  rw [Query.sequence,Kind.add,← normalize_wave p.modes,Query.evaluate]
  dsimp only
  split
  · rename_i h
    have e := (sufficient p.kind _ h).add (p.tail.correct p.kind)
    exact ⟨fun h => congrArg some (e.unique h),fun h => (Option.some.inj h) ▸ e⟩
  · rename_i h
    refine ⟨fun h' => ?_,by simp⟩
    have e := h'.sub (p.tail.correct p.kind)
    simp only [Rat.add_sub_cancel] at e
    exact (h (necessary p.kind _ (normalize_nodup _) e)).elim

open Classical in
noncomputable def limit (u : Nat → Rat) : Option Rat :=
  if h : ∃ x, Tends u x then some (Classical.choose h) else none

theorem limit_exact (p : Query) : limit p.sequence = p.evaluate := by
  rw [limit]
  split
  · rename_i h
    exact ((evaluation p _).mp (Classical.choose_spec h)).symm
  · rename_i h
    cases e : p.evaluate with
    | none => rfl
    | some x => exact (h ⟨x,(evaluation p _).mpr e⟩).elim

/-- Undefined data suppresses the query, even for a convergence test. -/
def mode (a q : Option Rat) : Option Mode := do return ⟨← a,← q⟩

def reciprocalTail (a b : Option Rat) (k : Nat) : Option Tail := do
  let c ← a
  let d ← b
  let j+1 := k | none
  if hd : 0 < d then
    return ⟨fun n => c * (1/(n+d)^(j+1)),
      by simpa only [Rat.mul_zero] using (reciprocal hd j).scale c⟩
  else none

def query (k : Kind) (test : Bool) (ms : List (Option Mode)) (ts : List (Option Tail)) :
    Option Query := do
  return ⟨k,← ms.mapM id,Tail.sum (← ts.mapM id),test⟩

def report (test : Bool) (v : Option Rat) : Option Rat :=
  if test then some (if v.isSome then 1 else 0) else v

noncomputable def reading (qs : List (Option Query)) : List (Option Rat) :=
  qs.map (fun q => q.bind fun p => report p.test (limit p.sequence))

def solve (qs : List (Option Query)) : List (Option Rat) :=
  qs.map (fun q => q.bind fun p => report p.test p.evaluate)

theorem exact (qs : List (Option Query)) : reading qs = solve qs := by
  simp only [reading,solve,limit_exact]

end Problema.Convergence

namespace Problema.Standard.ConvergentSeries

structure Input where
  queries : List (Option Convergence.Query)
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Convergence.reading i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Convergence.solve i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Convergence.exact i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.ConvergentSeries
