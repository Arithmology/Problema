import Problema.Sets

/- Proof rules for replacing a search by arithmetic. The lists only witness
   completeness in Prop. A certificate evaluates the arithmetic alone. -/
namespace Problema.Counting
open Sets

variable {X Y : Type} {p q : X → Prop} {r : Y → Prop} {m n : Nat}

def Size (p : X → Prop) (n : Nat) : Prop :=
  ∃ xs : List X, xs.Nodup ∧ (∀ x, x ∈ xs ↔ p x) ∧ xs.length = n

theorem Size.valid (h : Size p n) : (Ask.count p).valid (some n) := by
  obtain ⟨xs,d,e,l⟩ := h
  exact Domain.count ⟨p,xs,e,d⟩ n l

theorem Size.congr (h : Size p n) (eq : ∀ x, p x ↔ q x) : Size q n :=
  (show p = q from funext fun x => propext (eq x)) ▸ h

theorem empty (h : ∀ x, ¬p x) : Size p 0 :=
  ⟨[], by simp, fun x => by simp [h x], rfl⟩

theorem single (a : X) (h : ∀ x, p x ↔ x = a) : Size p 1 :=
  ⟨[a], by simp, fun x => by simp [h x], rfl⟩

theorem Size.image (h : Size p n) (f : X → Y) (g : Y → X)
    (left : ∀ x, p x → g (f x) = x)
    (eq : ∀ y, r y ↔ ∃ x, p x ∧ f x = y) : Size r n := by
  obtain ⟨xs,d,e,l⟩ := h
  refine ⟨xs.map f, ?_, fun y => by simp only [List.mem_map,e,eq], by simp [l]⟩
  apply List.pairwise_map.mpr
  apply d.imp_of_mem
  intro x y hx hy ne same
  apply ne
  rw [← left x ((e x).mp hx), same, left y ((e y).mp hy)]

theorem Size.via (h : Size p n) (f : X → Y) (g : Y → X)
    (left : ∀ x, p x → g (f x) = x) (send : ∀ x, p x → r (f x))
    (back : ∀ y, r y → p (g y) ∧ f (g y) = y) : Size r n := by
  refine h.image f g left fun y => ⟨fun hy => ⟨_,back y hy⟩, ?_⟩
  rintro ⟨x,hx,rfl⟩
  exact send x hx

theorem Size.add (hp : Size p n) (hq : Size q m) (dis : ∀ x, p x → ¬ q x) :
    Size (fun x => p x ∨ q x) (n+m) := by
  obtain ⟨xs,dx,ex,lx⟩ := hp
  obtain ⟨ys,dy,ey,ly⟩ := hq
  refine ⟨xs ++ ys, List.nodup_append.mpr ⟨dx,dy,?_⟩,
    fun x => by simp [ex,ey], by simp [lx,ly]⟩
  rintro a ha _ hb rfl
  exact dis a ((ex a).mp ha) ((ey a).mp hb)

theorem Size.sub (hp : Size p n) (hq : Size q m) (sub : ∀ x, q x → p x) :
    Size (fun x => p x ∧ ¬ q x) (n-m) := by
  classical
  obtain ⟨xs,dx,ex,rfl⟩ := hp
  obtain ⟨ys,dy,ey,rfl⟩ := hq
  let zs := xs.filter fun x => decide (¬q x)
  have dz : zs.Nodup := dx.sublist List.filter_sublist
  have ez (x) : x ∈ zs ↔ p x ∧ ¬ q x := by simp [zs,ex]
  have d : (ys ++ zs).Nodup := by
    refine List.nodup_append.mpr ⟨dy,dz,?_⟩
    rintro a ha _ hb rfl
    exact ((ez a).mp hb).2 ((ey a).mp ha)
  have e : (ys ++ zs).Perm xs := by
    apply (List.perm_ext_iff_of_nodup d dx).mpr
    intro x
    simp only [List.mem_append,ex,ey,ez]
    by_cases h : q x
    · simp [h,sub x h]
    · simp [h]
  exact ⟨zs,dz,ez,by rw [← e.length_eq, List.length_append, Nat.add_sub_cancel_left]⟩

/-- Distinct labels describe disjoint classes of the same size. -/
theorem uniform (h : Size p n) (group : X → Y → Prop)
    (each : ∀ x, p x → Size (group x) m)
    (dis : ∀ x z y, group x y → group z y → x = z) :
    Size (fun y => ∃ x, p x ∧ group x y) (n*m) := by
  obtain ⟨xs,d,e,rfl⟩ := h
  simp only [← e] at each ⊢
  clear e
  induction xs with
  | nil => simp; exact empty fun _ => id
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp d
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    have rest := ih nd (fun z hz => each z (List.mem_cons_of_mem _ hz))
    refine ((each x (by simp)).add rest ?_).congr ?_
    · rintro y hx ⟨z,hz,g⟩
      exact fresh ((dis x z y hx g).symm ▸ hz)
    · intro y
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]

theorem Size.product (hp : Size p n) (hr : Size r m) :
    Size (fun z : X × Y => p z.1 ∧ r z.2) (n*m) := by
  have h := uniform hp (fun x (z : X × Y) => z.1 = x ∧ r z.2)
    (m := m) (fun x _ => hr.image (Prod.mk x) Prod.snd (by simp) (by
      rintro ⟨a,b⟩
      simp [eq_comm,and_comm]))
    (fun x y z a b => a.1.symm.trans b.1)
  exact h.congr fun z => by simp [← and_assoc]

end Problema.Counting
