import Problema.Generalize

namespace Problema.Generalize
open Links Window PowerWindow

-- Share an answer across different source representations. Agreement
-- modulo the observed period preserves *all* smaller cost windows.
variable {m : Nat} {p : Line} {f : Map} {rs : List Rule} {A B : Nat}

theorem simultaneous {a b n k : Nat} (co : Nat.Coprime a b)
    (x : n%a=k%a) (y : n%b=k%b) : n%(a*b)=k%(a*b) := by
  have oriented {i j : Nat} (h : i≤j) (u : i%a=j%a) (v : i%b=j%b) :
      i%(a*b)=j%(a*b) := by
    have div (d : Nat) (e : i%d=j%d) : d ∣ j-i := by
      have g : i%d+d*(i/d)=i := Nat.mod_add_div ..
      have l : i%d+d*(j/d)=j := by rw [e,Nat.mod_add_div]
      exact ⟨j/d-i/d,by rw [Nat.mul_sub];omega⟩
    obtain ⟨r,w⟩ := co.mul_dvd_of_dvd_of_dvd (div _ u) (div _ v)
    rw [show j=i+a*b*r by omega,Nat.add_mul_mod_self_left]
  rcases Nat.le_total n k with h|h
  · exact oriented h x y
  exact (oriented h x.symm y.symm).symm

def aligned (p : Line) (rs : List Rule) (m : Nat) :=
  decide (p.base<p.stride ∧ p.stride ∣ m) &&
  rs.all fun r =>
    let q := (r.link p).source
    decide (q.base<q.stride ∧ q.stride ∣ m)

def meeting (f : Map) (n i j : Nat) :=
  Meets f.walk f.walk (fun x w => 0<w ∧ w<x) n i j

private theorem asHit (c : aligned p rs m) {i j t : Nat} :
    hit rs i j t ↔ ∃ r ∈ rs, r.steps≤i ∧ r.back≤j ∧
      p.atK t%(r.link p).source.stride=(r.link p).source.base := by
  have exact (r : Rule) (h : r ∈ rs) :
      r.index.Has t ↔ p.atK t%(r.link p).source.stride=(r.link p).source.base := by
    have less := (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp c).2 r h)).1
    have e (k : Nat) : (r.link p).source.atK k=p.atK (r.index.atK k) := Window.part ..
    constructor
    · rintro ⟨k,rfl⟩
      rw [← e,Line.atK,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt less]
    intro g
    let k := p.atK t/(r.link p).source.stride
    have u := e k
    rw [Line.atK,← g] at u
    unfold k at u
    rw [Nat.mod_add_div] at u
    exact ⟨_,Nat.eq_of_mul_eq_mul_left
      (Nat.lt_of_le_of_lt (Nat.zero_le _) (of_decide_eq_true (Bool.and_eq_true_iff.mp c).1).1)
      (Nat.add_left_cancel u)⟩
  constructor
  · rintro ⟨r,h,l,b,e⟩
    exact ⟨r,h,l,b,(exact r h).mp e⟩
  rintro ⟨r,h,l,b,e⟩
  exact ⟨r,h,l,b,(exact r h).mpr e⟩

theorem uniform (ok : Window.check f p A B rs) (c : aligned p rs m)
    {i j : Nat} (hi : i≤A) (hj : j≤B) (n t : Nat) (a : n%m=p.atK t%m) :
    meeting f n i j ↔ joint f p i j t := by
  obtain ⟨less,div⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp c).1
  have rem : n%p.stride=p.base := by
    rw [← Nat.mod_mod_of_dvd n div,a,Nat.mod_mod_of_dvd _ div,
      Line.atK,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt less]
  let u := n/p.stride
  have e : n=p.atK u := by rw [Line.atK,← rem];exact (Nat.mod_add_div ..).symm
  have g : meeting f n i j ↔ joint f p i j u := by
    exact iff_of_eq (congrArg (fun z => meeting f z i j) e)
  rw [g,Window.exact_at ok hi hj,Window.exact_at ok hi hj,asHit c,asHit c]
  have same (r : Rule) (h : r ∈ rs) :
      p.atK u%(r.link p).source.stride=p.atK t%(r.link p).source.stride := by
    have v := (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp c).2 r h)).2
    rw [← e,← Nat.mod_mod_of_dvd _ v,a,Nat.mod_mod_of_dvd _ v]
  constructor <;> rintro ⟨r,h,l,b,w⟩ <;> exact ⟨r,h,l,b,by simpa only [same r h] using w⟩

theorem ordinary {h d : Nat} {zs : List Address} (ok : PowerWindow.check h d 2 B p zs)
    (c : aligned p (zs.map Address.rule) (4*m)) (co : Nat.Coprime 4 m)
    {i j : Nat} (hi : i≤2) (hj : j≤B) (n t : Nat) (bits : n%4=3)
    (a : n%m=tower h d t%m) :
    meeting collatz n i j ↔ solution h d i j t := by
  obtain ⟨⟨fit,_⟩,w⟩ := And.imp_left Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok)
  have last : tower h d t%4=3 := by
    have lo := (of_decide_eq_true fit).1
    obtain ⟨z,e⟩ := Nat.pow_dvd_pow 2 (show 2≤exponent h d t by unfold exponent;omega)
    have pos := Nat.two_pow_pos (exponent h d t)
    unfold tower
    rw [e] at pos ⊢
    change 0<4*z at pos
    change (4*z-1)%4=3
    omega
  have x := simultaneous co (bits.trans last.symm) a
  rw [index fit t] at x
  rw [uniform w c hi hj n _ x]
  simp only [solution,Meets,joint,index fit t]

theorem includeClass {h d : Nat} {zs : List Address} (ok : PowerWindow.check h d 2 B p zs)
    (c : aligned p (zs.map Address.rule) (4*m)) (co : Nat.Coprime 4 m)
    (n t : Nat) (pos : 1<n) (a : n%m=tower h d t%m) :
    meeting collatz n 2 B ↔ n%4≠3 ∨ solution h d 2 B t := by
  by_cases bits : n%4=3
  · simp only [ordinary ok c co (Nat.le_refl _) (Nat.le_refl _) n t bits a,bits,ne_eq,
      not_true_eq_false,false_or]
  obtain ⟨i,u,w,q,l,e⟩ := simple n pos bits
  exact iff_of_true ⟨w,⟨q,l⟩,i,u,0,Nat.zero_le _,e⟩ (Or.inl bits)

end Problema.Generalize
