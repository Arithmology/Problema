import Problema.Generalize

namespace Problema.Precision
open Links PowerWindow Generalize Counting

variable {xs ys : List Line} {P : Nat → Prop} {m : Nat}

theorem size (c : clear m xs) :
    Size (fun t => t<m ∧ belongs xs t) (weight m xs) := by
  obtain ⟨len,nd,mem⟩ := block c
  exact ⟨cells m xs,nd,mem,len⟩

theorem reduce (c : clear m xs) (t : Nat) :
    belongs xs t ↔ belongs xs (t%m) := by
  have div : ∀ l ∈ xs, l.stride ∣ m := by
    induction xs with
    | nil => simp
    | cons l ls ih =>
      rw [clear,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at c
      intro r h
      rcases List.mem_cons.mp h with e|u
      · exact e.symm ▸ c.1.1.2
      exact ih c.2 _ u
  constructor <;> rintro ⟨r,h,e⟩ <;> exact ⟨r,h,by simpa only [Nat.mod_mod_of_dvd t (div r h)] using e⟩

-- The coarser rows can also merge siblings. Prove the reverse inclusion
-- by cardinality, without traversing the (possibly huge) common period.
theorem merge (a : clear m xs) (b : clear m ys) (inc : inside xs ys)
    (equal : weight m xs=weight m ys) (pos : 0<m) (t : Nat) :
    belongs xs t ↔ belongs ys t := by
  refine ⟨subset inc t,fun h => ?_⟩
  apply (reduce a t).mpr
  apply Classical.byContradiction
  intro no
  have r := (size b).sub (size a) (fun u c => ⟨c.1,subset inc u c.2⟩)
  obtain ⟨zs,_,e,g⟩ := r
  rw [equal,Nat.sub_self] at g
  have bad := (e (t%m)).mpr ⟨⟨Nat.mod_lt _ pos,(reduce b t).mp h⟩,fun v => no v.2⟩
  simp [List.eq_nil_of_length_eq_zero g] at bad

def test (xs : List Line) (t : Nat) := xs.any fun l => t%l.stride == l.base

theorem test_iff (t : Nat) : test xs t ↔ belongs xs t := by
  simp [test,belongs]

def exactDepth (rows fine coarse : List Line) (m radix d x : Nat) :=
  decide (0<m ∧ 1<radix) && clear m fine && clear m coarse &&
  inside rows fine && inside fine rows && inside fine coarse &&
  decide (weight m fine=weight m coarse) && clear (radix^d) coarse &&
  (d == 0 || (test coarse x && !test coarse (x+radix^(d-1))))

def sharp (P : Nat → Prop) (radix d x : Nat) :=
  (∀ e, Sufficient P (fun t => t%radix^e) ↔ d≤e) ∧
  (0<d → ∀ u, let t := x+radix^d*u
              P t ∧ ¬ P (t+radix^(d-1)))

theorem compressed {rows fine coarse : List Line} {r d x : Nat}
    (exact : ∀ t, P t ↔ belongs rows t)
    (ok : exactDepth rows fine coarse m r d x) :
    ∀ t, P t ↔ belongs coarse t := by
  simp only [exactDepth,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨pos,_⟩,a⟩,b⟩,l⟩,u⟩,inc⟩,sz⟩,_⟩,_⟩ := ok
  intro t
  exact (exact t).trans ((Iff.intro (subset l t) (subset u t)).trans (merge a b inc sz pos t))

theorem certify {rows fine coarse : List Line} {r d x : Nat}
    (exact : ∀ t, P t ↔ belongs rows t)
    (ok : exactDepth rows fine coarse m r d x) : sharp P r d x := by
  have eq := compressed exact ok
  simp only [exactDepth,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨⟨_,c⟩,sep⟩ := ok
  have periodic : Sufficient P (fun t => t%r^d) := by
    intro s t e
    dsimp only at e
    rw [eq,eq,reduce c s,reduce c t,e]
  have twins (hd : 0<d) (v : Nat) :
      P (x+r^d*v) ∧ ¬ P (x+r^d*v+r^(d-1)) := by
    obtain ⟨h,no⟩ := sep.resolve_left (by omega)
    rw [periodic _ x (Nat.add_mul_mod_self_left ..),
      periodic (x+r^d*v+r^(d-1)) (x+r^(d-1)) (by dsimp only; rw [Nat.add_right_comm,Nat.add_mul_mod_self_left])]
    rw [eq,eq,← test_iff,← test_iff]
    exact ⟨h,by simp [no]⟩
  refine ⟨fun e => ⟨fun h => ?_,fun le s t st => ?_⟩,twins⟩
  · by_cases v : d≤e
    · exact v
    obtain ⟨yes,no⟩ := twins (by omega) 0
    exact False.elim (distinguish (f:=fun t => t%r^e) (by
      have q := Nat.pow_dvd_pow r (show e≤d-1 by omega)
      rw [Nat.add_mod _ (r^(d-1)),Nat.mod_eq_zero_of_dvd q,Nat.add_zero,Nat.mod_mod]) yes no h)
  apply periodic
  dsimp only at st ⊢
  rw [← Nat.mod_mod_of_dvd s (Nat.pow_dvd_pow r le),st,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow r le)]

theorem line {f : Map} {p : Line} {rs : List Window.Rule} {a b : Nat}
    (c : Window.check f p a b rs) (t : Nat) :
    Window.joint f p a b t ↔ belongs (rs.map Window.Rule.index) t := by
  rw [Window.exact_at c (Nat.le_refl _) (Nat.le_refl _)]
  simp only [Window.check,Bool.and_eq_true] at c
  have good := List.all_eq_true.mp c.1.2
  constructor
  · rintro ⟨r,h,_,_,k,rfl⟩
    have z := of_decide_eq_true (Bool.and_eq_true_iff.mp (good r h)).2
    exact ⟨_,List.mem_map_of_mem h,by rw [Line.atK,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z.2.2]⟩
  rintro ⟨_,m,e⟩
  obtain ⟨r,h,rfl⟩ := List.mem_map.mp m
  have z := of_decide_eq_true (Bool.and_eq_true_iff.mp (good r h)).2
  exact ⟨r,h,z.1,z.2.1,t/r.index.stride,by rw [Line.atK,← e,Nat.mod_add_div]⟩

theorem powers {h d a b : Nat} {zs : List Address} {p : Line}
    (c : PowerWindow.check h d a b p zs) (t : Nat) :
    solution h d a b t ↔ belongs (pieces zs) t := by
  rw [PowerWindow.exact_at c (Nat.le_refl _) (Nat.le_refl _)]
  have l := (Bool.and_eq_true_iff.mp c).2
  simp only [Window.check,Bool.and_eq_true] at l
  constructor
  · rintro ⟨z,m,_,_,e⟩
    exact ⟨_,List.mem_map_of_mem m,e⟩
  rintro ⟨_,m,e⟩
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
  have g := List.all_eq_true.mp l.1.2 z.rule (List.mem_map_of_mem hz)
  have w := of_decide_eq_true (Bool.and_eq_true_iff.mp g).2
  exact ⟨z,hz,w.1,w.2.1,e⟩

end Problema.Precision
