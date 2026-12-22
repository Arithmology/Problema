import Problema.Block

namespace Problema.Window

/- The two histories may even have different starting types. Only their
   observations, and the relation authorizing a premise, are shared. -/
variable {X W Y : Type}

def Meets (left : X → Nat → Y) (right : W → Nat → Y)
    (allows : X → W → Prop) (x : X) (a b : Nat) :=
  ∃ w, allows x w ∧ ∃ i ≤ a, ∃ j ≤ b, left x i = right w j

theorem transfer {left right : X → Nat → Y} {D P : X → Prop} {rank : X → Nat}
    {start : W → X} {allows : W → X → Prop} {a b : W → Nat}
    (lower : ∀ t w, allows t w → D w ∧ rank w < rank (start t))
    (same : ∀ x w i j, left x i = right w j → (P x ↔ P w)) :
    Dependency.Method D rank P (fun x => ∃ t, x=start t ∧
      Meets (fun t => left (start t)) right allows t (a t) (b t)) := by
  rintro _ _ ⟨t,rfl,w,h,i,_,j,_,e⟩ ih
  exact (same _ _ _ _ e).mpr (ih w (lower t w h).1 (lower t w h).2)

/-- The next question is precisely the old one restricted to the misses.
    Its full answer is independent of the order in which cuts were made. -/
def residual (D hit : X → Prop) : Meaning X (X → Prop) :=
  ⟨none, fun x => D x ∧ ¬ hit x, .all⟩

theorem refine (D H K : X → Prop) :
    (residual (residual D H).feasible K).feasible = (residual D (fun x => H x ∨ K x)).feasible := by
  funext x
  exact propext (by simp [residual, Meaning.feasible, and_assoc])

/-- Each unfinished instance must pass to a smaller design state, with a
    proof lifting a solution back. The number of stages need not be bounded
    over the family. The proposition P can itself request a witness. -/
theorem recursive {D : X → Prop} {done : X → W → Prop} {P : X → Prop}
    (rank : X → Nat)
    (finish : ∀ x w, D x → done x w → P x)
    (next : ∀ x, (residual D (fun x => ∃ w, done x w)).feasible x →
      ∃ y, D y ∧ rank y < rank x ∧ (P y → P x)) :
    ∀ x, D x → P x := by
  have step : Dependency.Method D rank P (fun _ => True) := by
    intro x dx _ ih
    by_cases h : ∃ w, done x w
    · obtain ⟨w,ok⟩ := h
      exact finish x w dx ok
    obtain ⟨y,dy,l,f⟩ := next x ⟨dx,h⟩
    exact f (ih y dy l)
  exact step.reduce.mpr (fun _ _ h => False.elim (h trivial))

open Links

/-- A rule is expressed on the input parameter itself. Offset + period * u
    produces every qualifying input and the other line gives its premise. -/
structure Rule where
  index : Line
  steps : Nat
  smaller : Line
  back : Nat

def Rule.link (p : Line) (r : Rule) : Link :=
  ⟨p.part r.index.stride r.index.base, r.steps, r.smaller, r.back⟩

def hit (rs : List Rule) (a b t : Nat) :=
  ∃ r ∈ rs, r.steps ≤ a ∧ r.back ≤ b ∧ r.index.Has t

def joint (f : Map) (p : Line) (a b t : Nat) :=
  Meets (fun t => f.walk (p.atK t)) f.walk (fun t w => 0<w ∧ w<p.atK t) t a b

variable {f : Map} {p : Line} {rs : List Rule} {a b : Nat}

theorem part (p : Line) (m r t : Nat) :
    (p.part m r).atK t = p.atK (r+m*t) := by
  simp only [Line.part, Line.atK, Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]

theorem sound (ok : rs.all fun r => (r.link p).check f) (t : Nat)
    (h : hit rs a b t) : joint f p a b t := by
  obtain ⟨r,m,i,j,u,rfl⟩ := h
  have v := Link.generalize (List.all_eq_true.mp ok r m) u
  simp only [Rule.link,part] at v
  exact ⟨_,⟨v.1,v.2.1⟩,_,i,_,j,v.2.2⟩

def admissible (f : Map) := decide (f.mul%2=1 ∧ f.add%2=1 ∧ f.add+2 ≤ f.mul)

/-- Bound every predecessor, including paths shorter than the allowance. -/
theorem upper (ok : admissible f) (w d j : Nat) (l : j ≤ d) :
    2^d*(f.walk w j+1) ≤ f.mul^d*(w+1) := by
  obtain ⟨_,_,h⟩ := of_decide_eq_true ok
  induction d generalizing j with
  | zero => rw [show j=0 by omega]; simp [Map.walk]
  | succ d ih =>
    cases j with
    | zero =>
      rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm, Nat.mul_right_comm (f.mul^d)]
      exact Nat.mul_le_mul (ih 0 (by omega)) (by omega)
    | succ j =>
      have g : 2*(f.walk w (j+1)+1) ≤ f.mul*(f.walk w j+1) := by
        rw [Map.walk,Map.step,Nat.mul_add f.mul,Nat.mul_one f.mul]
        split
        · have := Nat.mul_le_mul_right (f.walk w j) (show 1 ≤ f.mul by omega)
          omega
        omega
      rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc (f.mul^d)]
      apply Nat.le_trans (Nat.mul_le_mul_left _ g)
      rw [Nat.mul_left_comm,Nat.mul_left_comm (f.mul^d)]
      exact Nat.mul_le_mul_left _ (ih _ (by omega))

def high (f : Map) (x y : Line) (d : Nat) :=
  decide (f.mul^d*x.base < 2^d*(y.base+1) ∧ f.mul^d*x.stride ≤ 2^d*y.stride)

private theorem prune {x y : Line} {d j t w : Nat} (ok : admissible f)
    (h : high f x y d) (lt : w<x.atK t) (l : j ≤ d) (e : f.walk w j=y.atK t) : False := by
  have low := Nat.le_trans (upper ok w d j l) (Nat.mul_le_mul_left _ lt)
  obtain ⟨u,v⟩ := of_decide_eq_true h
  rw [e,Line.atK,Line.atK,Nat.add_right_comm,Nat.mul_add,Nat.mul_add (f.mul^d),
    ← Nat.mul_assoc,← Nat.mul_assoc (f.mul^d)] at low
  have := Nat.mul_le_mul_right t v
  omega

-- A previously certified pair can discharge an entire inverse branch.
def covered (rs : List Rule) (i j : Nat) (z : Line) :=
  rs.any fun r => decide (r.steps ≤ i ∧ r.back ≤ j ∧ z.base%r.index.stride=r.index.base ∧
    r.index.stride ∣ z.stride)

private theorem skip {i j : Nat} {z : Line} (h : covered rs i j z) (t : Nat)
    (l : i ≤ a) (k : j ≤ b) : hit rs a b (z.atK t) := by
  obtain ⟨r,m,c⟩ := List.any_eq_true.mp h
  obtain ⟨u,v,e,q,g⟩ := of_decide_eq_true c
  refine ⟨r,m,Nat.le_trans u l,Nat.le_trans v k,z.base/r.index.stride+q*t,?_⟩
  rw [Line.atK,Line.atK,g,Nat.mul_add,← e,← Nat.add_assoc,Nat.mod_add_div,Nat.mul_assoc]

def factor (f : Map) (y : Line) := if f.mul ∣ y.stride then 1 else f.mul

def undo (f : Map) (y : Line) : Line :=
  ⟨(2*y.base-f.add)/f.mul,2*(y.stride/f.mul)⟩

/-- The odd predecessor need not be integral on the entire current line.
    Refine only that branch. No divisibility assumption on a witness. -/
def checkOdd (f : Map) (y : Line) (recur : Line → Bool) :=
  if 2*y.base%f.mul ≠ f.add%f.mul then true
  else decide (f.add ≤ 2*y.base) && recur (undo f y)

def explains (f : Map) (rs : List Rule) (i j : Nat) (x y z : Line) : Nat → Bool
  | 0 => decide (x.base ≤ y.base ∧ x.stride ≤ y.stride) || covered rs i j z
  | d+1 =>
    high f x y (d+1) ||
    if x.base ≤ y.base ∧ x.stride ≤ y.stride then
     explains f rs i (j+1) x ⟨2*y.base,2*y.stride⟩ z d &&
     (List.range (factor f y)).all fun r =>
       checkOdd f (y.part (factor f y) r) fun pre =>
         explains f rs i (j+1) (x.part (factor f y) r) pre (z.part (factor f y) r) d
    else covered rs i j z

private theorem odd_exact {y : Line} {recur : Line → Bool} {v t : Nat}
    (p : 0<f.mul) (m : f.mul ∣ y.stride) (e : 2*y.atK t=f.mul*v+f.add)
    (ok : checkOdd f y recur) : recur (undo f y) ∧ v=(undo f y).atK t := by
  obtain ⟨q,g⟩ := m
  have eq : 2*y.base+f.mul*(2*(q*t))=f.mul*v+f.add := by
    rw [Line.atK,g,Nat.mul_add,Nat.mul_assoc f.mul,Nat.mul_left_comm 2 f.mul] at e
    exact e
  have r := congrArg (·%f.mul) eq
  rw [Nat.add_mul_mod_self_left, Nat.add_comm (f.mul*v), Nat.add_mul_mod_self_left] at r
  rw [checkOdd,ite_eq_right (fun h => h r),Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.2,?_⟩
  simp only [Line.atK,undo]
  change v=(2*y.base-f.add)/f.mul+2*(y.stride/f.mul)*t
  rw [g,Nat.mul_div_cancel_left _ p,Nat.mul_assoc]
  have z : 2*y.base-f.add + f.mul*(2*(q*t))=f.mul*v := by omega
  have := congrArg (·/f.mul) z
  rw [Nat.add_mul_div_left _ _ p,Nat.mul_div_cancel_left _ p] at this
  exact this.symm

private theorem impossible {x y : Line} {t w : Nat}
    (ok : decide (x.base ≤ y.base ∧ x.stride ≤ y.stride)) (lt : w<x.atK t)
    (e : w=y.atK t) : False := by
  obtain ⟨u,v⟩ := of_decide_eq_true ok
  exact Nat.not_lt_of_ge (Nat.add_le_add u (Nat.mul_le_mul_right _ v)) (e ▸ lt)

theorem necessary {i : Nat} (ok : admissible f) (l : i ≤ a)
    (d j k : Nat) (x y z : Line) (t w : Nat) (cert : explains f rs i j x y z d)
    (lt : w<x.atK t) (depth : k ≤ d) (budget : j+k ≤ b) (e : f.walk w k=y.atK t) :
    hit rs a b (z.atK t) := by
  induction d generalizing j k x y z t with
  | zero =>
    rw [explains,Bool.or_eq_true] at cert
    rcases cert with c|c
    case inr => exact skip c t l (by omega)
    rw [show k=0 by omega,Map.walk] at e
    exact False.elim (impossible c lt e)
  | succ d ih =>
    rw [explains,Bool.or_eq_true] at cert
    rcases cert with c|c
    · exact False.elim (prune ok c lt depth e)
    split at c
    case isFalse => exact skip c t l (by omega)
    rename_i size
    obtain ⟨even,odds⟩ := Bool.and_eq_true_iff.mp c
    cases k with
    | zero => exact False.elim (impossible (decide_eq_true size) lt e)
    | succ k =>
      rw [Map.walk,Map.step] at e
      split at e
      · apply ih (j+1) k x _ z t even lt (by omega) (by omega)
        change f.walk w k=2*y.base+2*y.stride*t
        rw [Nat.mul_assoc,← Nat.mul_add]
        unfold Line.atK at e
        omega
      rename_i parity
      obtain ⟨u,v,h⟩ := of_decide_eq_true ok
      have pos : 0<f.mul := by omega
      have mod : (f.mul*f.walk w k+f.add)%2=0 := by
        rw [Nat.add_mod,Nat.mul_mod,u,v,show f.walk w k%2=1 by omega]
      have eq : 2*y.atK t=f.mul*f.walk w k+f.add := by omega
      let m := factor f y
      have pm : 0<m := by unfold m factor;split <;> omega
      let r := t%m
      have ml : f.mul ∣ (y.part m r).stride := by
        change f.mul ∣ y.stride*m
        unfold m factor
        split
        · rw [Nat.mul_one];assumption
        exact Nat.dvd_mul_left _ _
      have partEq (p : Line) : (p.part m r).atK (t/m)=p.atK t := by
        rw [part];unfold r;rw [Nat.mod_add_div]
      rw [← partEq y] at eq
      obtain ⟨pre,ev⟩ := odd_exact pos ml eq
        (List.all_eq_true.mp odds r (List.mem_range.mpr (Nat.mod_lt _ pm)))
      rw [← partEq x] at lt
      rw [← partEq z]
      exact ih (j+1) k _ _ _ (t/m) pre lt (by omega) (by omega) ev

-- If the previous source point is odd throughout the line, an odd
-- predecessor can only repeat the previous junction. Share that proof.
def shared (f : Map) (p : Line) (i : Nat) :=
  let v := travel f (i-1) p
  let y := travel f i p
  decide (0<i ∧ v.base%2=1 ∧ v.stride%2=0 ∧ p.base ≤ y.base ∧ p.stride ≤ y.stride)

def point (f : Map) (p : Line) (i b : Nat) (rs : List Rule) :=
  let y := travel f i p
  if shared f p i then
    b == 0 || explains f rs i 1 p ⟨2*y.base,2*y.stride⟩ ⟨0,1⟩ (b-1)
  else explains f rs i 0 p y ⟨0,1⟩ b

private theorem odd_injective {x y : Nat} (ok : admissible f) (xo : x%2=1) (yo : y%2=1)
    (e : f.step x=f.step y) : x=y := by
  obtain ⟨u,v,_⟩ := of_decide_eq_true ok
  have bit (n : Nat) (o : n%2=1) : (f.mul*n+f.add)%2=0 := by
    rw [Nat.add_mod,Nat.mul_mod,u,v,o]
  have := bit x xo
  have := bit y yo
  rw [Map.step,Map.step,ite_eq_right (show x%2≠0 by omega),ite_eq_right (show y%2≠0 by omega)] at e
  exact Nat.eq_of_mul_eq_mul_left (show 0<f.mul by omega) (by omega)

def check (f : Map) (p : Line) (a b : Nat) (rs : List Rule) :=
  admissible f && decide (0<p.base ∧ 0<p.stride ∧ 2^a ∣ p.stride) &&
    rs.all (fun r => (r.link p).check f &&
      decide (r.steps ≤ a ∧ r.back ≤ b ∧ r.index.base < r.index.stride)) &&
    (List.range (a+1)).all fun i => point f p i b rs

variable {A B : Nat}

theorem exact_at (ok : check f p A B rs) (ha : a ≤ A) (hb : b ≤ B) (t : Nat) :
    joint f p a b t ↔ hit rs a b t := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨adm,_,_,div⟩,good⟩,all⟩ := ok
  constructor
  · rintro ⟨w,⟨_,lt⟩,i,l,j,k,e⟩
    induction i using Nat.strongRecOn generalizing j with
    | ind i ih =>
      have le := Nat.le_trans l ha
      have ev (r : Nat) (u : r ≤ A) := travel_exact (f:=f) (l:=p)
        (Nat.dvd_trans (Nat.pow_dvd_pow 2 u) div) t
      have h := List.all_eq_true.mp all _ (List.mem_range.mpr (Nat.lt_succ_of_le le))
      simp only [point] at h
      split at h
      case isFalse =>
        have v := necessary (b:=b) adm l B 0 j p _ _ t w h lt (by omega) (by omega)
          (e.symm.trans (ev _ le).symm)
        simpa only [Line.atK,Nat.one_mul,Nat.zero_add] using v
      rename_i s
      obtain ⟨ip,o,g,h₁,h₂⟩ := of_decide_eq_true s
      cases i with
      | zero => omega
      | succ i =>
        simp only [Nat.add_sub_cancel] at o g
        change f.walk (p.atK t) (i+1)=f.walk w j at e
        cases j with
        | zero =>
          rw [Map.walk] at e
          have u := Nat.add_le_add h₁ (Nat.mul_le_mul_right t h₂)
          rw [e.symm.trans (ev _ le).symm] at lt
          exact False.elim (Nat.not_lt_of_ge u lt)
        | succ j =>
          by_cases even : f.walk w j%2=0
          · have step := (Bool.or_eq_true_iff.mp h).resolve_left (by simp;omega)
            have eq := e.symm.trans (ev _ le).symm
            rw [Map.walk,Map.step,ite_eq_left even] at eq
            have v := necessary (b:=b) adm l (B-1) 1 j p _ _ t w step lt (by omega) (by omega)
              (by simp only [Line.atK,Nat.mul_assoc,← Nat.mul_add];unfold Line.atK at eq;omega)
            simpa only [Line.atK,Nat.one_mul,Nat.zero_add] using v
          have odd : f.walk (p.atK t) i%2=1 := by
            rw [← ev i (by omega),Line.atK,Nat.add_mod,Nat.mul_mod,o,g]
            simp
          rw [Map.walk,Map.walk] at e
          exact ih i (by omega) (by omega) j (by omega) (odd_injective adm odd (by omega) e)
  apply sound
  exact List.all_eq_true.mpr (fun r m => (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp good r m)).1)

def allOf (H : X → Prop) : Meaning X (X → Prop) := ⟨none,H,.all⟩

theorem release {H K : X → Prop} (e : ∀ t, H t ↔ K t) :
    Released (allOf H) (allOf K) (allOf K).problem K :=
  ⟨⟨rfl,funext (fun t => propext (e t)),rfl,rfl⟩,trivial,fun _ => Iff.rfl⟩

theorem remaining {D H K : X → Prop} (e : ∀ t, H t ↔ K t) :
    let r := residual D K
    Released (residual D H) r r.problem r.feasible :=
  release (H:=fun t => D t ∧ ¬ H t) (K:=fun t => D t ∧ ¬ K t)
    (fun t => and_congr_right fun _ => not_congr (e t))

theorem method {P : Nat → Prop} (inv : Invariant f P)
    (ok : check f p A B rs) (ha : a ≤ A) (hb : b ≤ B) :
    Dependency.Method (fun n => 0<n) id P (fun n => ∃ t, n=p.atK t ∧ hit rs a b t) := by
  have stable (n i : Nat) : P (f.walk n i) ↔ P n := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Map.walk,inv,ih]
  have h := transfer (left:=f.walk) (right:=f.walk) (start:=p.atK) (P:=P)
    (D:=fun n => 0<n) (rank:=id) (a:=fun _ => a) (b:=fun _ => b)
    (allows:=fun t w => 0<w ∧ w<p.atK t) (fun _ _ l => l)
    (fun x w i j e => by rw [← stable x i,e,stable])
  rintro n hn ⟨t,e,k⟩
  exact h n hn ⟨t,e,(exact_at ok ha hb t).mpr k⟩

-- Characterize the cost frontier pointwise even when two rules overlap.
def minimal (R : Nat → Nat → Nat → Prop) (a b t : Nat) :=
  R a b t ∧ ∀ i ≤ a, ∀ j ≤ b, R i j t → i=a ∧ j=b

theorem frontier {H K : Nat → Nat → Nat → Prop}
    (exactAt : ∀ {i j}, i ≤ A → j ≤ B → ∀ t, H i j t ↔ K i j t)
    (ha : a ≤ A) (hb : b ≤ B) (t : Nat) :
    minimal H a b t ↔ minimal K a b t := by
  refine and_congr (exactAt ha hb t) ?_
  constructor <;> intro h i u j v g
  · exact h i u j v ((exactAt (Nat.le_trans u ha) (Nat.le_trans v hb) t).mpr g)
  exact h i u j v ((exactAt (Nat.le_trans u ha) (Nat.le_trans v hb) t).mp g)

theorem support (ok : check f p A B rs) :
    Coverage (joint f p A B) (rs.head?.map fun r => r.index.base) := by
  cases rs with
  | nil =>
    rintro ⟨t,h⟩
    obtain ⟨r,m,_⟩ := (exact_at ok (Nat.le_refl A) (Nat.le_refl B) t).mp h
    contradiction
  | cons r rs =>
    have g := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    have u := List.all_eq_true.mp g r (List.mem_cons_self ..)
    obtain ⟨l,k,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp u).2
    exact (exact_at ok (Nat.le_refl A) (Nat.le_refl B) _).mpr
      ⟨r,List.mem_cons_self ..,l,k,0,by simp [Line.atK]⟩

/-- Continue with the smaller premise until the exact residual is reached.
    Both step counts compose even if the junctions on the middle history
    are in the opposite order. -/
def used (p : Line) (rs : List Rule) (a b n : Nat) :=
  ∃ t, n=p.atK t ∧ hit rs a b t

theorem close (ok : check f p A B rs) (ha : a ≤ A) (hb : b ≤ B) :
    ∀ n, 0<n → ∃ z, 0<z ∧ z≤n ∧ ¬ used p rs a b z ∧
      ∃ i ≤ a*(n-z), ∃ j ≤ b*(n-z), f.walk n i=f.walk z j := by
  refine recursive (D:=fun n => 0<n) (done:=fun n (_ : Unit) => ¬ used p rs a b n) id ?_ ?_
  · intro x _ pos miss
    exact ⟨x,pos,Nat.le_refl _,miss,0,Nat.zero_le _,0,Nat.zero_le _,rfl⟩
  rintro n ⟨_,h⟩
  have yes : used p rs a b n := Classical.byContradiction fun no => h ⟨(),no⟩
  obtain ⟨t,rfl,v⟩ := yes
  obtain ⟨w,⟨pos,lt⟩,i,u,j,k,e⟩ := (exact_at ok ha hb t).mpr v
  refine ⟨w,pos,lt,?_⟩
  rintro ⟨z,pz,lz,miss,i',u',j',k',e'⟩
  have cost (m : Nat) : m+m*(w-z) ≤ m*(p.atK t-z) := by
    rw [Nat.add_comm m,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨z,pz,by omega,miss,i+i',Nat.le_trans (Nat.add_le_add u u') (cost _),
    j'+j,by rw [Nat.add_comm]; exact Nat.le_trans (Nat.add_le_add k k') (cost _),?_⟩
  change f.walk (p.atK t) i = f.walk w j at e
  rw [Block.add,e,← Block.add,Nat.add_comm j,Block.add, e',← Block.add]

end Problema.Window
