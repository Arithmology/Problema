import Problema.Links

namespace Problema.Links

/-- A page can be replaced by any verified subdivision with the same
    starting progression and final period. Keep proof size local. -/
structure Page (f : Map) (s : Nat) (l : Line) (left : Nat) where
  tree : Tree
  ok : tree.check f s l
  count : tree.todo.length = left

variable {f : Map} {l : Line} {s r i j : Nat}

def Page.two (p : Page f s (l.part 2 0) i) (q : Page f s (l.part 2 1) j) :
    Page f s l (i+j) :=
  ⟨.two p.tree q.tree, by simp only [Tree.check,p.ok,q.ok,Bool.and_self],
    by simp [Tree.todo,p.count,q.count]⟩

def Page.three {k : Nat} (p : Page f s (l.part 3 0) i) (q : Page f s (l.part 3 1) j)
    (u : Page f s (l.part 3 2) k) : Page f s l (i+(j+k)) :=
  ⟨.three p.tree q.tree u.tree, by simp only [Tree.check,p.ok,q.ok,u.ok,Bool.and_self],
    by simp [Tree.todo,p.count,q.count,u.count]⟩

def Page.Left (p : Page f s l i) := Pending s p.tree.todo

theorem Page.full (p : Page f s ⟨2,1⟩ i) : Report f 2 1 s p.tree :=
  report (by decide) (by decide) p.ok

theorem Page.exact (p : Page f s ⟨2,1⟩ i) (n : Nat) :
    p.Left n ↔ 2 ≤ n ∧ ¬ Used p.tree.book n := by
  simpa only [Left,Nat.mod_one,and_true] using p.full.remainder n

/-- Intersect the unmatched sets, even when a smaller premise of one
    catalogue belongs to a class discharged by the other. -/
theorem Page.intersection (p : Page f s ⟨2,1⟩ i) (q : Page f r ⟨2,1⟩ j)
    {P : Nat → Prop} (inv : Invariant f P) (one : P 1) :
    (∀ n, 0 < n → P n) ↔ ∀ n, p.Left n → q.Left n → P n := by
  have a := (method p.full.lemmas inv).union (method q.full.lemmas inv)
  rw [a.reduce]
  constructor
  · intro h n hp hq
    rw [p.exact] at hp
    rw [q.exact] at hq
    exact h n (by omega) (fun u => u.elim hp.2 hq.2)
  intro h n pos outside
  by_cases eq : n = 1
  · exact eq.symm ▸ one
  exact h n ((p.exact n).mpr ⟨by omega,fun u => outside (.inl u)⟩)
    ((q.exact n).mpr ⟨by omega,fun u => outside (.inr u)⟩)

private theorem divides {n m k : Nat} (e : n%k = m%k) : k ∣ n-m := by
  have u := Nat.mod_add_div n k
  have v := Nat.mod_add_div m k
  rw [← show k*(n/k)-k*(m/k) = n-m by omega]
  exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

private def pairs (s r : Nat) (x y : List Nat) :=
  x.flatMap (fun n => y.map (fun m => (n%s,m%r)))

private theorem size (s r : Nat) (x y : List Nat) :
    (pairs s r x y).length = x.length*y.length := by
  induction x with
  | nil => simp [pairs]
  | cons a xs ih =>
    unfold pairs at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

/-- Every block contains at most this many distinct surviving starts.
    Use an injection, without enumerating the product period. -/
theorem product_bound {x y : List Nat}
    (cop : Nat.Coprime s r) (start : Nat) (xs : List Nat) (nd : xs.Nodup)
    (live : ∀ n ∈ xs, start ≤ n ∧ n < start+s*r ∧ Pending s x n ∧ Pending r y n) :
    xs.length ≤ x.length*y.length := by
  let ys := xs.map fun n => (n%s,n%r)
  have no : ys.Nodup := by
    apply List.pairwise_map.mpr
    apply nd.imp_of_mem
    intro x y hx hy ne eq
    obtain ⟨a,b,_⟩ := live x hx
    obtain ⟨c,d,_⟩ := live y hy
    obtain ⟨u,v⟩ := Prod.mk.inj eq
    have e := cop.mul_dvd_of_dvd_of_dvd (divides u) (divides v)
    have g := cop.mul_dvd_of_dvd_of_dvd (divides u.symm) (divides v.symm)
    rcases Nat.lt_or_gt_of_ne ne with lt|lt
    · have := Nat.le_of_dvd (show 0 < y-x by omega) g
      omega
    have := Nat.le_of_dvd (show 0 < x-y by omega) e
    omega
  have sub : ys ⊆ pairs s r x y := by
    intro z hz
    obtain ⟨n,h,rfl⟩ := List.mem_map.mp hz
    obtain ⟨_,_,⟨b,hb,k,ek⟩,⟨a,ha,l,el⟩⟩ := live n h
    refine List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨a,ha,?_⟩⟩
    exact Prod.ext (by rw [ek];simp [Line.atK]) (by rw [el];simp [Line.atK])
  have le := no.length_le_of_subset sub
  rw [size] at le
  simpa [ys] using le

theorem Page.bound (p : Page f s ⟨2,1⟩ i) (q : Page f r ⟨2,1⟩ j)
    (cop : Nat.Coprime s r) (start : Nat) (xs : List Nat) (nd : xs.Nodup)
    (live : ∀ n ∈ xs, start ≤ n ∧ n < start+s*r ∧ p.Left n ∧ q.Left n) :
    xs.length ≤ i*j := by
  have h := product_bound (x := p.tree.todo) (y := q.tree.todo) cop start xs nd live
  rw [p.count,q.count] at h
  exact h

theorem Page.collatz (p : Page Links.collatz s ⟨2,1⟩ i)
    (q : Page Links.collatz r ⟨2,1⟩ j) :
    (∀ n, 0 < n → ∃ t, Collatz.orbit n t = 1) ↔
      ∀ n, p.Left n → q.Left n → Reaches n :=
  p.intersection q collatz_invariant ⟨0,rfl⟩

end Problema.Links
