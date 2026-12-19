import Problema.Lattice

namespace Problema.Lattice

variable {n m : Nat} {p : Row n → Prop}

def bounds (cs : List (Form n)) (x : Row n) := ∀ c ∈ cs, c x ≤ 0

namespace Line
variable (s : Line p)

def slope (f : Form n) := f s.b - f s.a

theorem along (f : Form n) (k : Int) :
    f (s.link.forward k) = f s.a + s.slope f * k := by
  rw [s.points, path, f.law, Int.mul_comm]
  rfl

def cuts : List (Form n) → Expr
  | [] => .free
  | c :: cs => .meet (.le (s.slope c) (-c s.a)) (cuts cs)

theorem cuts_iff (cs : List (Form n)) (k : Int) :
    (s.cuts cs).holds k ↔ bounds cs (s.link.forward k) := by
  induction cs with
  | nil => simp [cuts, Expr.holds, bounds]
  | cons c cs ih =>
    rw [cuts, Expr.holds, ih, Expr.holds]
    simp only [bounds, List.forall_mem_cons, s.along c]
    apply and_congr_left
    intro _
    omega

def restrict (cs : List (Form n)) : Line (fun x => p x ∧ bounds cs x) :=
  ⟨s.a, s.b, s.region.meet (s.cuts cs), ⟨s.link.forward, s.link.inverse, by
    intro k
    rw [Expr.holds, s.cuts_iff, s.link.exact, and_right_comm], fun y hy =>
      s.link.right y hy.1⟩, s.points⟩

def optimum (f : Form n) : Decision (Ask.optimize p f) :=
  if pos : 0 < s.slope f then
    s.link.optimum f id (by
      intro x y
      rw [s.along, s.along, Int.add_le_add_iff_left, Int.mul_le_mul_left pos]
      rfl) s.region.minimum
  else if neg : s.slope f < 0 then
    s.link.optimum f (fun k => -k) (by
      intro x y
      rw [s.along, s.along, Int.add_le_add_iff_left,
          ← Int.mul_le_mul_left (b := -x) (c := -y) (show 0 < -s.slope f by omega), Int.neg_mul_neg, Int.neg_mul_neg])
      s.region.maximum
  else
    s.link.optimum f (fun _ => 0) (by
      intro x y
      rw [s.along, s.along, show s.slope f = 0 by omega]
      simp) s.region.choose.constant

def universal (cs : List (Form n)) :
    Decision (Ask.prove (∀ x, p x → bounds cs x)) :=
  let rec check (ds : List (Form n)) :
      Decidable (∀ k, s.region.holds k → (s.cuts ds).holds k) :=
    match ds with
    | [] => isTrue fun _ _ => trivial
    | c :: more => Expr.checkBoth (s.region.checkBound (s.slope c) (-c s.a)) (check more)
  Expr.universal s.link (bounds cs) (check cs) (s.cuts_iff cs)

end Line

/-- Each modular equality has its own hidden, uniquely determined quotient. -/
structure Remainder (n : Nat) where
  lhs : Form n
  modulus : Int
  pos : 0 < modulus
  rhs : Form n

structure System (n m : Nat) where
  equal : List (Form n)
  cuts : List (Form n)
  mods : Fin m → Remainder n

def visible (x : Row (n + m)) : Row n := fun i => x (i.castAdd m)

def Form.lift (m : Nat) (f : Form n) : Form (n + m) :=
  ⟨fun x => f (visible x), fun _ _ _ _ => f.law _ _ _ _⟩

namespace System

variable (s : System n m)

/-- Direct public semantics. Quotients never occur in an answer. -/
def holds (x : Row n) : Prop :=
  equations s.equal x ∧ bounds s.cuts x ∧
  ∀ i, (s.mods i).lhs x % (s.mods i).modulus = (s.mods i).rhs x

def expand (x : Row n) : Row (n + m) :=
  Fin.addCases x fun i => (s.mods i).lhs x / (s.mods i).modulus

theorem visible_expand (x : Row n) : visible (s.expand x) = x := by
  funext i
  simp only [expand, visible, Fin.addCases_left]

def equalities :=
  s.equal.map (Form.lift m) ++ List.ofFn (fun i =>
    let d := s.mods i
    ((d.lhs.lift m).sub (d.rhs.lift m)).sub ((Form.var (i.natAdd n)).scale d.modulus))

def restrictions :=
  s.cuts.map (Form.lift m) ++
  List.ofFn (fun i => ((s.mods i).rhs.lift m).scale (-1)) ++
  List.ofFn (fun i => ((s.mods i).rhs.lift m).sub (.const ((s.mods i).modulus - 1)))

private theorem divide (a b d q : Int) (pos : 0 < d) :
    (a - b - d * q = 0 ∧ -1 * b ≤ 0 ∧ b - (d - 1) ≤ 0) ↔
    a % d = b ∧ a / d = q := by
  constructor
  · intro h
    have e : a = b + d * q := by omega
    rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega),
      Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
      Int.zero_add]
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    have := Int.emod_add_mul_ediv a d
    have := Int.emod_lt_of_pos a pos
    have := Int.emod_nonneg a (by omega : d ≠ 0)
    omega

private theorem all_ofFn (f : Fin m → Form n) (p : Form n → Prop) :
    (∀ e ∈ List.ofFn f, p e) ↔ ∀ i, p (f i) := by
  constructor
  · exact fun h i => h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact h i

theorem expanded (x : Row (n + m)) :
    (equations s.equalities x ∧ bounds s.restrictions x) ↔
      s.holds (visible x) ∧ s.expand (visible x) = x := by
  simp only [equalities, restrictions, equations, bounds, List.forall_mem_append,
    List.forall_mem_map, all_ofFn,
    Form.lift, Form.sub, Form.scale, Form.var, Form.const]
  constructor
  · rintro ⟨⟨he,hq⟩,⟨hc,hl⟩,hu⟩
    have hd := fun i => (divide _ _ _ _ (s.mods i).pos).mp ⟨hq i, hl i, hu i⟩
    refine ⟨⟨he,hc,fun i => (hd i).1⟩, ?_⟩
    funext j
    cases j using Fin.addCases with
    | left i => simp only [expand, visible, Fin.addCases_left]
    | right i => simpa only [expand, Fin.addCases_right] using (hd i).2
  · rintro ⟨⟨he,hc,hm⟩,fixed⟩
    have hd := fun i => (divide _ _ _ (x (i.natAdd n)) (s.mods i).pos).mpr
      ⟨hm i, by simpa only [expand, Fin.addCases_right] using congrFun fixed (i.natAdd n)⟩
    exact ⟨⟨he, fun i => (hd i).1⟩, ⟨hc, fun i => (hd i).2.1⟩, fun i => (hd i).2.2⟩

def solve (h : Thin (equations s.equalities)) : Line s.holds :=
  let l := (eliminate s.equalities h).restrict s.restrictions
  let hide : Reduction (fun x => equations s.equalities x ∧ bounds s.restrictions x) s.holds :=
    ⟨visible, s.expand, s.expanded, fun y _ => s.visible_expand y⟩
  ⟨visible l.a, visible l.b, l.region, l.link.comp hide, by
    funext k
    change visible (l.link.forward k) = _
    rw [l.points]
    rfl⟩

end System
end Problema.Lattice
