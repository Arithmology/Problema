import Problema.Standard
import Problema.Coordinate

namespace Problema.Plane

open Coordinate (Point distanceSq distance_nonneg distance_zero)

structure Triple (α : Type) where
  a : α
  b : α
  c : α

abbrev Triangle := Triple Point

/-- A global similarity, with k the ratio of squared distances. -/
def Motion (k : Rat) (f : Point → Point) :=
  Function.Surjective f ∧ ∀ x y, distanceSq (f x) (f y) = k * distanceSq x y

def Carries (t u : Triangle) (k : Rat) :=
  0 < k ∧ ∃ f, Motion k f ∧ f t.a = u.a ∧ f t.b = u.b ∧ f t.c = u.c

def Sides (t u : Triangle) (k : Rat) :=
  distanceSq u.a u.b = k * distanceSq t.a t.b ∧
  distanceSq u.a u.c = k * distanceSq t.a t.c ∧
  distanceSq u.b u.c = k * distanceSq t.b t.c

theorem necessary {t u : Triangle} {k : Rat} (h : Carries t u k) : Sides t u k := by
  obtain ⟨_,f,⟨_,d⟩,a,b,c⟩ := h
  unfold Sides
  rw [← a,← b,← c,d,d,d]
  exact ⟨rfl,rfl,rfl⟩

private theorem cancel {x y d : Rat} (hd : d ≠ 0) (h : x*d = y*d) : x = y := by
  have eq := congrArg (· / d) h
  rwa [Rat.mul_div_cancel hd,Rat.mul_div_cancel hd] at eq

private theorem dist_ne {a b : Point} (h : a ≠ b) : distanceSq a b ≠ 0 :=
  mt (distance_zero _ _).mp h

private theorem dist_pos {a b : Point} (h : a ≠ b) : 0 < distanceSq a b :=
  Rat.lt_of_le_of_ne (distance_nonneg _ _) (Ne.symm (dist_ne h))

def dot (a b x : Point) := (b.1-a.1)*(x.1-a.1) + (b.2-a.2)*(x.2-a.2)

/-- Signed twice-area. -/
def turn (a b x : Point) := (b.1-a.1)*(x.2-a.2) - (b.2-a.2)*(x.1-a.1)

def signed (rev : Bool) (x : Rat) := if rev then -x else x

def place (a b : Point) (s t : Rat) : Point :=
  (a.1 + (b.1-a.1)*s - (b.2-a.2)*t, a.2 + (b.2-a.2)*s + (b.1-a.1)*t)

theorem frame (a b : Point) (s t : Rat) :
    dot a b (place a b s t) = s * distanceSq a b ∧
    turn a b (place a b s t) = t * distanceSq a b := by
  unfold dot turn place distanceSq
  dsimp only
  constructor <;> grind

theorem cosine (a b x : Point) :
    2 * dot a b x = distanceSq a b + distanceSq a x - distanceSq b x := by
  unfold dot distanceSq
  grind

theorem gram (a b x : Point) :
    dot a b x * dot a b x + turn a b x * turn a b x = distanceSq a x * distanceSq a b := by
  unfold dot turn distanceSq
  grind

theorem separation (a b x y : Point) :
    (dot a b x - dot a b y)*(dot a b x - dot a b y) +
    (turn a b x - turn a b y)*(turn a b x - turn a b y) =
      distanceSq x y * distanceSq a b := by
  unfold dot turn distanceSq
  grind

theorem determined {a b x y : Point} (h : a ≠ b)
    (u : dot a b x = dot a b y) (v : turn a b x = turn a b y) : x = y := by
  have e := separation a b x y
  rw [u,v] at e
  have z : distanceSq x y * distanceSq a b = 0 := by rw [← e]; grind
  exact (distance_zero x y).mp ((Rat.mul_eq_zero.mp z).resolve_right (dist_ne h))

def transfer (rev : Bool) (a b p q x : Point) : Point :=
  place p q (dot a b x / distanceSq a b) (signed rev (turn a b x) / distanceSq a b)

theorem coordinates (rev : Bool) {a b p q : Point} {k : Rat} (h : a ≠ b)
    (r : distanceSq p q = k * distanceSq a b) (x : Point) :
    dot p q (transfer rev a b p q x) = k * dot a b x ∧
    turn p q (transfer rev a b p q x) = k * signed rev (turn a b x) := by
  have eq (s : Rat) : s / distanceSq a b * distanceSq p q = k*s := by
    rw [r,← Rat.mul_assoc,Rat.mul_comm _ k,Rat.mul_assoc,Rat.div_mul_cancel (dist_ne h)]
  unfold transfer
  rw [(frame _ _ _ _).1,(frame _ _ _ _).2,eq,eq]
  exact ⟨rfl,rfl⟩

theorem anchors (rev : Bool) {a b p q : Point} {k : Rat} (h : a ≠ b) (g : p ≠ q)
    (r : distanceSq p q = k * distanceSq a b) :
    transfer rev a b p q a = p ∧ transfer rev a b p q b = q := by
  have left (u v : Point) : dot u v u = 0 ∧ turn u v u = 0 := by
    unfold dot turn
    grind
  have right (u v : Point) : dot u v v = distanceSq u v ∧ turn u v v = 0 := by
    unfold dot turn distanceSq
    grind
  constructor
  · apply determined g
    · rw [(coordinates rev h r a).1,(left _ _).1,(left _ _).1,Rat.mul_zero]
    · rw [(coordinates rev h r a).2,(left _ _).2,(left _ _).2]
      cases rev <;> simp [signed]
  · apply determined g
    · rw [(coordinates rev h r b).1,(right _ _).1,(right _ _).1,r]
    · rw [(coordinates rev h r b).2,(right _ _).2,(right _ _).2]
      cases rev <;> simp [signed]

theorem similarity (rev : Bool) {a b p q : Point} {k : Rat} (h : a ≠ b) (g : p ≠ q)
    (r : distanceSq p q = k * distanceSq a b) : Motion k (transfer rev a b p q) := by
  have coord := coordinates rev h r
  constructor
  · intro z
    let x := transfer rev p q a b z
    have u := frame a b (dot p q z / distanceSq p q) (signed rev (turn p q z) / distanceSq p q)
    have eq (s : Rat) : k * (s / distanceSq p q * distanceSq a b) = s := by
      rw [← Rat.mul_assoc,Rat.mul_comm k,Rat.mul_assoc,← r,Rat.div_mul_cancel (dist_ne g)]
    apply Exists.intro x
    apply determined g
    · rw [(coord x).1, show dot a b x = _ from u.1,eq]
    · rw [(coord x).2, show turn a b x = _ from u.2]
      cases rev
      · exact eq _
      · simp only [signed,ite_true,Rat.mul_neg,Rat.neg_neg,eq]
  · intro x y
    apply cancel (dist_ne g)
    rw [← separation p q,(coord x).1,(coord y).1,(coord x).2,(coord y).2,r]
    have w := congrArg (fun s => k*k*s) (separation a b x y)
    cases rev <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] <;> grind

theorem dot_scale {t u : Triangle} {k : Rat} (h : Sides t u k) :
    dot u.a u.b u.c = k * dot t.a t.b t.c := by
  apply cancel (show (2 : Rat) ≠ 0 by decide)
  rw [Rat.mul_comm,cosine,h.1,h.2.1,h.2.2,Rat.mul_assoc,Rat.mul_comm _ 2,cosine]
  grind

/-- SSS determines both frame coordinates up to the sign of the area. -/
theorem orientation {t u : Triangle} {k : Rat} (h : Sides t u k) :
    ∃ rev, turn u.a u.b u.c = k * signed rev (turn t.a t.b t.c) := by
  have g := gram u.a u.b u.c
  rw [dot_scale h,h.1,h.2.1] at g
  have eq := congrArg (fun s => k*k*s) (gram t.a t.b t.c)
  let x := turn u.a u.b u.c
  let y := k * turn t.a t.b t.c
  have z : (x-y)*(x+y) = 0 := by unfold x y; grind
  rcases Rat.mul_eq_zero.mp z with e|e
  · exact ⟨false,show x = y by grind⟩
  · refine ⟨true,?_⟩
    simp only [signed,ite_true,Rat.mul_neg]
    exact show x = -y by grind

theorem transfer_carries (rev : Bool) {t : Triangle} {p q : Point} {k : Rat}
    (h : t.a ≠ t.b) (g : p ≠ q) (hk : 0 < k)
    (r : distanceSq p q = k * distanceSq t.a t.b) :
    Carries t ⟨p,q,transfer rev t.a t.b p q t.c⟩ k :=
  ⟨hk,_,similarity rev h g r,(anchors rev h g r).1,(anchors rev h g r).2,rfl⟩

private theorem from_base {t u : Triangle} {k : Rat} (h : t.a ≠ t.b) (hk : 0 < k)
    (s : Sides t u k) : Carries t u k := by
  have g : u.a ≠ u.b := mt (distance_zero _ _).mpr
    (Rat.ne_of_gt (s.1 ▸ Rat.mul_pos hk (dist_pos h)))
  obtain ⟨rev,sign⟩ := orientation s
  have anchor := anchors rev h g s.1
  have coord := coordinates rev h s.1 t.c
  exact ⟨hk,_,similarity rev h g s.1,anchor.1,anchor.2,
    determined g (coord.1.trans (dot_scale s).symm) (coord.2.trans sign.symm)⟩

def collapsed (t : Triangle) := t.a = t.b ∧ t.a = t.c

instance (t : Triangle) : Decidable (collapsed t) := by unfold collapsed; infer_instance

private theorem translation (a p : Point) :
    Carries ⟨a,a,a⟩ ⟨p,p,p⟩ 1 := by
  let f := fun x : Point => (x.1-a.1+p.1,x.2-a.2+p.2)
  have anchor : f a = p := by apply Prod.ext <;> dsimp [f] <;> grind
  refine ⟨by decide,f,⟨?_,?_⟩,anchor,anchor,anchor⟩
  · intro y
    refine ⟨(y.1+a.1-p.1,y.2+a.2-p.2),?_⟩
    apply Prod.ext <;> dsimp [f] <;> grind
  · intro x y
    dsimp [f,distanceSq]
    grind

theorem sss {t u : Triangle} {k : Rat} (hk : 0 < k)
    (valid : collapsed t → k = 1) : Carries t u k ↔ Sides t u k := by
  refine ⟨necessary,fun h => ?_⟩
  by_cases hab : t.a = t.b
  · have ab : u.a = u.b := (distance_zero _ _).mp (by
      rw [h.1,(distance_zero _ _).mpr hab,Rat.mul_zero])
    by_cases hac : t.a = t.c
    · have ac : u.a = u.c := (distance_zero _ _).mp (by
        rw [h.2.1,(distance_zero _ _).mpr hac,Rat.mul_zero])
      rw [valid ⟨hab,hac⟩]
      have ht : t = ⟨t.a,t.a,t.a⟩ := by
        change (⟨t.a,t.b,t.c⟩ : Triangle) = _
        rw [← hab,← hac]
      have hu : u = ⟨u.a,u.a,u.a⟩ := by
        change (⟨u.a,u.b,u.c⟩ : Triangle) = _
        rw [← ab,← ac]
      exact ht.symm ▸ hu.symm ▸ translation t.a u.a
    · have s : Sides ⟨t.a,t.c,t.b⟩ ⟨u.a,u.c,u.b⟩ k := by
        have sym (x y : Point) : distanceSq x y = distanceSq y x := by unfold distanceSq; grind
        exact ⟨h.2.1,h.1,by dsimp only; rw [sym u.c,sym t.c,h.2.2]⟩
      obtain ⟨_,f,m,a,c,b⟩ := from_base hac hk s
      exact ⟨hk,f,m,a,b,c⟩
  · exact from_base hab hk h

theorem congruence (t u : Triangle) : Carries t u 1 ↔ Sides t u 1 :=
  sss (by decide) (fun _ => rfl)

/-- When the first two vertices coincide, use the other incident side.
    Two singletons can always use a translation. -/
def ratio (t u : Triangle) :=
  if t.a ≠ t.b then distanceSq u.a u.b / distanceSq t.a t.b
  else if t.a ≠ t.c then distanceSq u.a u.c / distanceSq t.a t.c
  else 1

theorem scale_unique {t u : Triangle} {k : Rat} (h : ¬collapsed t)
    (m : Carries t u k) : ratio t u = k := by
  have s := necessary m
  unfold ratio
  split
  · rename_i e
    rw [s.1,Rat.mul_div_cancel (dist_ne e)]
  · split
    · rename_i e
      rw [s.2.1,Rat.mul_div_cancel (dist_ne e)]
    · unfold collapsed at h
      grind

theorem similar_iff (t u : Triangle) :
    (∃ k, Carries t u k) ↔ 0 < ratio t u ∧ Sides t u (ratio t u) := by
  have single (h : collapsed t) : ratio t u = 1 := by simp [ratio,← h.1,← h.2]
  constructor
  · rintro ⟨k,m⟩
    by_cases h : collapsed t
    · rw [single h]
      have s := necessary m
      have bc := h.1.symm.trans h.2
      simp only [Sides,(distance_zero _ _).mpr h.1,(distance_zero _ _).mpr h.2,
        (distance_zero _ _).mpr bc,Rat.mul_zero] at s
      refine ⟨by decide,?_⟩
      simp only [Sides,(distance_zero _ _).mpr h.1,(distance_zero _ _).mpr h.2,
        (distance_zero _ _).mpr bc,Rat.mul_zero]
      exact s
    · rw [scale_unique h m]
      exact ⟨m.1,necessary m⟩
  · exact fun h => ⟨_,(sss h.1 single).mpr h.2⟩

def Unique {α : Type} (p : α → Prop) (x : α) := p x ∧ ∀ y, p y → y = x

/-- Singletons admit multiple scales. The choice of 1 in ratio is only
    a witness for similarity, never a uniquely determined measurement. -/
theorem one_scale {t u : Triangle} {k : Rat} :
    Unique (Carries t u) k ↔ ¬collapsed t ∧ Carries t u k := by
  constructor
  · rintro ⟨m,only⟩
    refine ⟨fun h => ?_,m⟩
    obtain ⟨_,f,_,a,b,c⟩ := m
    have ab : u.a = u.b := by rw [← a,← b,h.1]
    have ac : u.a = u.c := by rw [← a,← c,h.2]
    have e : Carries t u 1 := by
      apply (congruence _ _).mpr
      simp only [Sides,← ab,← ac,← h.1,← h.2,Rat.one_mul,and_self]
      rw [(distance_zero _ _).mpr rfl,(distance_zero _ _).mpr rfl]
    let g := fun x : Point => (2*(x.1-t.a.1)+u.a.1,2*(x.2-t.a.2)+u.a.2)
    have ga : g t.a = u.a := by apply Prod.ext <;> dsimp [g] <;> grind
    have d : Carries t u 4 := by
      refine ⟨by decide,g,⟨?_,?_⟩,ga,by rw [← h.1,ga,ab],by rw [← h.2,ga,ac]⟩
      · intro y
        refine ⟨((y.1-u.a.1)/2+t.a.1,(y.2-u.a.2)/2+t.a.2),?_⟩
        have mul (s : Rat) : s/2*2 = s := Rat.div_mul_cancel (by decide)
        have := mul (y.1-u.a.1)
        have := mul (y.2-u.a.2)
        apply Prod.ext <;> dsimp [g] <;> grind
      · intro x y
        dsimp [g,distanceSq]
        grind
    exact (by decide : (1 : Rat) ≠ 4) ((only 1 e).trans (only 4 d).symm)
  · exact fun ⟨h,m⟩ => ⟨m,fun _ n => (scale_unique h n).symm.trans (scale_unique h m)⟩

/-- Transfer a triangle onto an ordered nonzero segment. Choose the
    orientation by comparing the signed areas before and after the map. -/
def Image (rev : Bool) (t : Triangle) (p q z : Point) :=
  t.a ≠ t.b ∧ p ≠ q ∧ ∃ k, Carries t ⟨p,q,z⟩ k ∧ turn p q z = k * signed rev (turn t.a t.b t.c)

def copy (rev : Bool) (t : Triangle) (p q : Point) : Option Point :=
  if t.a ≠ t.b ∧ p ≠ q then some (transfer rev t.a t.b p q t.c) else none

theorem copy_exact (rev : Bool) (t : Triangle) (p q z : Point) :
    copy rev t p q = some z ↔ Image rev t p q z := by
  constructor
  · unfold copy
    split
    · rintro eq
      rename_i h
      rw [← Option.some.inj eq]
      let k := distanceSq p q / distanceSq t.a t.b
      have hk : 0 < k := by
        unfold k
        rw [Rat.div_def]
        exact Rat.mul_pos (dist_pos h.2) (Rat.inv_pos.mpr (dist_pos h.1))
      have r : distanceSq p q = k * distanceSq t.a t.b :=
        (Rat.div_mul_cancel (dist_ne h.1)).symm
      exact ⟨h.1,h.2,k,transfer_carries rev h.1 h.2 hk r,(coordinates rev h.1 r t.c).2⟩
    · simp
  · rintro ⟨h,g,k,m,sign⟩
    rw [copy,ite_eq_left ⟨h,g⟩]
    have s := necessary m
    have frameEq := coordinates rev h s.1 t.c
    exact congrArg some (determined g (frameEq.1.trans (dot_scale s).symm)
      (frameEq.2.trans sign.symm))

theorem reflection {a b : Point} (h : a ≠ b) :
    Motion 1 (transfer true a b a b) ∧
    ∀ x, transfer true a b a b (transfer true a b a b x) = x := by
  have r : distanceSq a b = 1 * distanceSq a b := (Rat.one_mul _).symm
  have c := coordinates true h r
  refine ⟨similarity true h h r,fun x => determined h ?_ ?_⟩
  · rw [(c _).1,(c _).1,Rat.one_mul,Rat.one_mul]
  · rw [(c _).2,(c _).2]
    simp [signed,Rat.one_mul]

def Equidistant (t : Triangle) (p : Point) :=
  distanceSq p t.a = distanceSq p t.b ∧ distanceSq p t.a = distanceSq p t.c

def center (t : Triangle) :=
  Coordinate.meet (Coordinate.Locus.radical t.a 0 t.b 0).compile
    (Coordinate.Locus.radical t.a 0 t.c 0).compile

theorem center_exact (t : Triangle) (z : Point) :
    center t = some z ↔ Unique (Equidistant t) z := by
  simp only [center,Coordinate.meet_exact,Coordinate.Locus.incidence,Coordinate.uniqueMeet,
    Coordinate.equidistant,Unique,Equidistant]
  grind

theorem fixes_line {a b : Point} (h : a ≠ b) (x : Point) :
    transfer true a b a b x = x ↔ turn a b x = 0 := by
  have c := coordinates true h (Rat.one_mul (distanceSq a b)).symm x
  simp only [Rat.one_mul,signed,ite_true] at c
  constructor
  · intro e
    rw [e] at c
    grind
  · exact fun hz => determined h c.1 (by rw [c.2,hz,Rat.neg_zero])

instance (t u : Triangle) (k : Rat) : Decidable (Sides t u k) := by
  unfold Sides
  infer_instance

def scale (t u : Triangle) : Option Rat :=
  if ¬collapsed t ∧ 0 < ratio t u ∧ Sides t u (ratio t u) then some (ratio t u) else none

theorem scale_exact (t u : Triangle) (k : Rat) :
    scale t u = some k ↔ Unique (Carries t u) k := by
  rw [one_scale]
  unfold scale
  constructor
  · split
    · intro e
      rename_i h
      rw [← Option.some.inj e]
      exact ⟨h.1,(sss h.2.1 (fun c => False.elim (h.1 c))).mpr h.2.2⟩
    · simp
  · rintro ⟨h,m⟩
    rw [ite_eq_left ⟨h,(similar_iff t u).mp ⟨k,m⟩⟩,scale_unique h m]

/-- Partial geometric operations specified over points and maps, independently
    of the evaluation of expressions. -/
structure Geometry where
  center : Triangle → Option Point
  copy : Bool → Triangle → Point → Point → Option Point
  congruent : Triangle → Triangle → Rat
  similar : Triangle → Triangle → Rat
  scale : Triangle → Triangle → Option Rat

open Classical in
noncomputable def select {α : Type} (p : α → Prop) : Option α :=
  if h : ∃ x, p x then some (Classical.choose h) else none

private theorem select_exact {α : Type} (p : α → Prop) (q : Option α)
    (h : ∀ x, q = some x ↔ p x) : select p = q := by
  unfold select
  split
  · rename_i e
    exact ((h _).mpr (Classical.choose_spec e)).symm
  · rename_i e
    cases q with
    | none => rfl
    | some x => exact False.elim (e ⟨x,(h x).mp rfl⟩)

open Classical in
noncomputable def geometry : Geometry where
  center t := select (Unique (Equidistant t))
  copy rev t p q := select (Image rev t p q)
  congruent t u := if Carries t u 1 then 1 else 0
  similar t u := if ∃ k, Carries t u k then 1 else 0
  scale t u := select (Unique (Carries t u))

def algorithm : Geometry where
  center := center
  copy := copy
  congruent t u := if Sides t u 1 then 1 else 0
  similar t u := if 0 < ratio t u ∧ Sides t u (ratio t u) then 1 else 0
  scale := scale

theorem operations_exact : geometry = algorithm := by
  unfold geometry algorithm
  congr 1
  · funext t
    exact select_exact _ _ (center_exact t)
  · funext rev t p q
    exact select_exact _ _ (copy_exact rev t p q)
  · funext t u
    simp only [congruence]
  · funext t u
    simp only [similar_iff]
  · funext t u
    exact select_exact _ _ (scale_exact t u)

inductive Construction where
  | given (x y : Option Rat)
  | circumcenter (a b c : Construction)
  | transfer (rev : Bool) (a b c p q : Construction)
  | reflect (x a b : Construction)

def Construction.eval (g : Geometry) : Construction → Option Point
  | .given x y => Coordinate.xy x y
  | .circumcenter a b c => do g.center ⟨← a.eval g,← b.eval g,← c.eval g⟩
  | .transfer rev a b c p q => do
    g.copy rev ⟨← a.eval g,← b.eval g,← c.eval g⟩ (← p.eval g) (← q.eval g)
  | .reflect x a b => do
    let u ← a.eval g
    let v ← b.eval g
    g.copy true ⟨u,v,← x.eval g⟩ u v

abbrev Figure := Triple Construction

def vertices (g : Geometry) (t : Figure) : Option Triangle := do
  return ⟨← t.a.eval g,← t.b.eval g,← t.c.eval g⟩

inductive Query where
  | abscissa (x : Construction)
  | ordinate (x : Construction)
  | distancesquared (x y : Construction)
  | congruent (t u : Figure)
  | similar (t u : Figure)
  | scalesquared (t u : Figure)

def Query.eval (g : Geometry) : Query → Option Rat
  | .abscissa x => (x.eval g).map Prod.fst
  | .ordinate x => (x.eval g).map Prod.snd
  | .distancesquared x y => do return distanceSq (← x.eval g) (← y.eval g)
  | .congruent t u => do return g.congruent (← vertices g t) (← vertices g u)
  | .similar t u => do return g.similar (← vertices g t) (← vertices g u)
  | .scalesquared t u => do g.scale (← vertices g t) (← vertices g u)

noncomputable def reading (qs : List Query) := qs.map (Query.eval geometry)

def solve (qs : List Query) := qs.map (Query.eval algorithm)

theorem exact (qs : List Query) : reading qs = solve qs := by
  rw [reading,operations_exact,solve]

end Problema.Plane

namespace Problema.Standard.Planes

structure Input where
  queries : List Plane.Query
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (Plane.reading i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Plane.solve i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Plane.exact i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Planes
