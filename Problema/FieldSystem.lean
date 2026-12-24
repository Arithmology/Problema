import Problema.Numbers

/-!
Linear systems over the rationals, every finite field and every number
field. Results report counts, or one coordinate of a field element.
-/

namespace Problema.FieldSystem

noncomputable def reading (K : Number.Field) (part n : Nat)
    (rows : List (Elimination.Column K.carrier)) (qs : List (Elimination.Query K.carrier)) :
    List (Option Rat) :=
  (Elimination.reading n rows qs).map (Number.view K part)

def solve (K : Number.Field) (part n : Nat)
    (rows : List (Elimination.Column K.carrier)) (qs : List (Elimination.Query K.carrier)) :
    List (Option Rat) :=
  (Elimination.solve n rows qs).map (Number.view K part)

theorem exact (K : Number.Field) (part n : Nat)
    (rows : List (Elimination.Column K.carrier)) (qs : List (Elimination.Query K.carrier)) :
    reading K part n rows qs = solve K part n rows qs := by
  rw [reading, solve, Elimination.exact]

end Problema.FieldSystem

namespace Problema.Standard.ExactSystems

structure Input where
  field : Number.Field
  part : Nat
  width : Nat
  rows : List (Elimination.Column field.carrier)
  queries : List (Elimination.Query field.carrier)
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat :=
  Rationals.values (FieldSystem.reading i.field i.part i.width i.rows i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (FieldSystem.solve i.field i.part i.width i.rows i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (FieldSystem.exact i.field i.part i.width i.rows i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.ExactSystems
