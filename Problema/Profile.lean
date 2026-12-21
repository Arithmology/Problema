import Problema.Pages

namespace Problema.Profile
open Collatz

def ones : List Bool → Nat
  | [] => 0
  | b::w => ones w + (if b then 1 else 0)

def height (n d : Nat) := ones (trace n d)

-- A forward scan avoids rebuilding prefixes during kernel evaluation.
def stepFast (x : Nat) := x/2 + x%2*(x+1)

def scan (n : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => (n%2) + scan (stepFast n) d

def cut (d : Nat) := if d = 0 then 0 else d*306/485+1

def bump : Nat → List Nat → List Nat
  | 0, [] => [1]
  | 0, x::xs => (x+1) :: xs
  | i+1, [] => 0 :: bump i []
  | i+1, x::xs => x :: bump i xs

def bins (d : Nat) : List Nat → List Nat
  | [] => []
  | n::ns => bump (scan n d - cut d) (bins d ns)

def aligned (d : Nat) (xs : List Nat) :=
  xs.all (fun n => decide (cut d ≤ scan n d))

def early (n x : Nat) : Nat → Bool
  | 0 => decide (x < n)
  | t+1 => decide (x < n) || early n (stepFast x) t

def safe (xs : List Nat) (t : Nat) :=
  xs.all (fun n => decide (100000 ≤ n) || early n n t)

def combine : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x::xs,y::ys => (x+y)::combine xs ys

def lows (xs : List Nat) := xs.filter (· < 100000)

abbrev Group (d : Nat) (xs counts small : List Nat) : Prop :=
  bins d xs = counts ∧ aligned d xs ∧ safe xs 135 ∧ lows xs = small

end Problema.Profile
