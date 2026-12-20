import Problema.Standard
import Problema.Reformulation
open Problema Problema.Standard Problema.Lattice

-- Resource limits in the JSON client do not restrict the formal domain.
def larger : Products.Input Int := ⟨.range 0 4096, fun _ => true, id, fun _ => true⟩
#guard (Products.run larger).answers.count.value == some (some 4097)
#guard (Products.run {larger with pool := .range 1 0}).answers.one.value.isNone

-- Every stage must preserve ties, false promises, infinity and empty sets.
def nested : Steps Int (Int × Int) :=
  .thenDo (.thenDo (.thenDo .start (.shift 5)) (.reflect 7)) (.define fun x => x * 2)
def whole := nested.solve (Bands.run (.free, 123))
#guard whole.answers.min.value.isNone
#guard whole.answers.max.value.isNone
#guard whole.answers.count.value == some none
#guard whole.answers.prove.value.isNone
#guard whole.answers.unique.value.isNone
#guard whole.answers.one.value.isSome
#guard whole.answers.all.value.isSome
#guard (match whole.answers.classify.value with | some .unbounded => true | _ => false)

-- The original roots are -2 and 3. Their new coordinates reverse order.
def rootsInput : Quadratics.Input := ⟨1,-1,-6,2⟩
def changedRoots := nested.solve (Quadratics.run rootsInput)
example : Verified (nested.design (Quadratics.reference rootsInput)) changedRoots :=
  (Quadratics.composable.2 rootsInput _ nested).1
#guard changedRoots.answers.count.value == some (some 2)
#guard changedRoots.answers.min.value == some (4,8)
#guard changedRoots.answers.max.value == some (-1,-2)
#guard changedRoots.answers.prove.value.isNone
#guard changedRoots.answers.unique.value.isNone
#guard (Quadratics.run ⟨2,-3,1,1⟩).answers.unique.value == some 1
#guard (Quadratics.run ⟨0,0,0,0⟩).answers.count.value == some none
#guard (Quadratics.run ⟨0,0,1,0⟩).answers.count.value == some (some 0)
#guard (Quadratics.run ⟨0,-3,12,4⟩).answers.min.value == some 4

-- Large exponents should never allocate a power with 10^30 digits.
#guard (Powers.run ⟨10^30,1,1⟩).answers.count.value == some (some 2)
#guard (Powers.run ⟨-(10^30),2,0⟩).answers.one.value.isNone
#guard (Powers.run ⟨1-10^30,-1,0⟩).answers.unique.value == some (-1)
#guard (Powers.run ⟨0,1,0⟩).answers.count.value == some none
#guard (Powers.run ⟨0,0,0⟩).answers.one.value.isNone
#guard (Powers.run ⟨99,2^99,1⟩).answers.unique.value == some 2
#guard (Powers.run ⟨3,-10^30,0⟩).answers.min.value == some (-(10^10))

-- Verify the constructive dimension test. The scope test ignores cuts.
def x : Form 2 := .var 0
def y : Form 2 := .var 1
def system (es : List (Form 2)) : System 2 0 := ⟨es, [], Fin.elim0⟩
def count {m : Nat} (s : System 2 m) : Option (Option Nat) :=
  if h : Thin (equations s.equalities) then
    (Lines.run ⟨s,x,[],h⟩).answers.count.value
  else none

-- Nested projections must remain practical at the public column limit.
#guard decide (Thin (equations ((List.finRange 12).map Form.var)))

#guard count (system []) == none
#guard count (system [.const 0]) == none
#guard count (system [x,y,x.add y]) == some (some 1)
#guard count (system [x,y,x.sub (.const 2)]) == some (some 0)
#guard count (system [(x.scale 4).sub ((y.scale 6).add (.const 3))]) == some (some 0)
#guard count (system [(x.scale (-4)).sub ((y.scale 6).add (.const 8))]) == some none

-- Test noncanonical remainders, signed values, and two quotients for
-- the same congruence. Neither hidden coordinate contributes a new answer.
def congruence (r : Int) : System 2 2 :=
  ⟨[x.sub y], [x.sub (.const 5), (x.scale (-1)).sub (.const 5)],
   fun _ => ⟨x, 3, by decide, .const r⟩⟩

#guard count (congruence 1) == some (some 4)
#guard count (congruence (-1)) == some (some 0)
#guard count (congruence 3) == some (some 0)

def testGoals (s : System 2 0) (f : Form 2) : Bool :=
  if h : Thin (equations s.equalities) then
    let a := (Lines.run ⟨s,f,[x],h⟩).answers
    a.min.value.isSome && a.max.value.isSome && a.prove.value.isNone
  else false

#guard testGoals (system [x.add y]) (x.add y)
#guard !(testGoals (system [x.add y]) x)

-- Exercise independent ground truth across signed and degenerate cases.
def grid (a b c : Int) : Bool :=
  let s : System 2 0 :=
    ⟨[((x.scale a).add (y.scale b)).sub (.const c)],
     [x.sub (.const 3), (x.scale (-1)).sub (.const 3),
      y.sub (.const 3), (y.scale (-1)).sub (.const 3)], Fin.elim0⟩
  let axis := [-3,-2,-1,0,1,2,3]
  let correct := axis.flatMap fun i => axis.filter fun j => a*i + b*j == c
  if a == 0 && b == 0 && c == 0 then count s == none
  else count s == some (some correct.length)

#guard ([-4,0,2] : List Int).all (fun a =>
  [-2,0,3].all fun b => [-5,0,1,8].all fun c => grid a b c)

-- A two-symbol schedule solved in subset coordinates. The cost distinguishes
-- the two symbols at position zero, leaving a tie for the minimum. The
-- universal claim is false. Both use the restored symbol, not the subset bit.
namespace Rewritten
open Problema.Counting
def schedules := Counting.last (Counting.binary 3 1 (by decide))
def result := schedules.run (Problema.Sets.layout [(3,1)])
  (fun r => if r.1 0 1 then 0 else 1, fun r => r.1 0 1)
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 3)
#guard (result.answers.min.value.map result.model.cost) == some 0
#guard (result.answers.max.value.map result.model.cost) == some 1
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)
end Rewritten

namespace Disconnected

def tails := nested.solve (Unions.run (.join (.le 1 (-2)) (.le (-1) (-2)), 100))
#guard tails.answers.one.value.isSome
#guard tails.answers.unique.value.isNone
#guard tails.answers.all.value.isSome
#guard tails.answers.count.value == some none
#guard tails.answers.min.value.isNone
#guard tails.answers.max.value.isNone
#guard tails.answers.prove.value.isNone
#guard (match tails.answers.classify.value with | some .unbounded => true | _ => false)

def radius : Int := 10^30
def shell : Region := .meet (.meet (.le 1 radius) (.le (-1) radius))
  (.exclude (.meet (.le 1 0) (.le (-1) 0)))
def translated := nested.solve (Unions.run (shell, radius))
#guard translated.answers.count.value == some (some (2*10^30))
#guard translated.answers.min.value == some (2+radius,4+2*radius)
#guard translated.answers.max.value == some (2-radius,4-2*radius)
#guard translated.answers.prove.value.isSome

-- Compare all arithmetic against a literal grid, including degenerate
-- coefficients, negation, overlap and reversed translated endpoints.
def window : Region := .meet (.le (-1) 6) (.le 1 6)
def agrees (a b k : Int) : Bool :=
  let e := Region.meet window (.move k (.reflect
    (.join (.le a b) (.exclude (.le b k)))))
  let xs := (List.range 13).map fun i => Int.ofNat i - 6
  let ys := xs.filter fun x => decide (a*(k-x) ≤ b ∨ k < b*(k-x))
  let s := e.space
  s.cardinality.value == some (some ys.length) &&
  s.minimum.value == ys.head? && s.maximum.value == ys.getLast? &&
  s.single.value == (if ys.length == 1 then ys.head? else none) &&
  (s.upper 0).value.isSome == ys.all (· ≤ 0)

def axis : List Int := [-3,-2,-1,0,1,2,3]
#guard axis.all fun a => axis.all fun b => axis.all fun k => agrees a b k

end Disconnected

namespace ExactFractions

def annotate : Steps Rat (Rat × Int) :=
  .thenDo (.thenDo .start (.define Rat.num)) (.shear (fun q => q.den))
def guarded : Rationals.Input :=
  ⟨[.div (.int 1) (.int 0), .guard .lt (.int 0) (.int 1) (.div (.int 3) (.int (-6))),
    .div (.int (-1)) (.int 2), .div (.int 1) (.int 3)], .div (.int 1) (.int 0)⟩
def result := annotate.solve (Rationals.run guarded)
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 2)
#guard result.answers.min.value == some (Rat.mk' (-1) 2,1)
#guard result.answers.max.value == some (Rat.mk' 1 3,4)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)
#guard (Rationals.run { guarded with terms := [] }).answers.prove.value.isSome

-- Distinguish adjacent fractions by integer arithmetic even when both
-- round to one in double precision.
def close (n : Int) : Rationals.Input :=
  ⟨[.div (.int n) (.int (n-1)), .div (.int (n+1)) (.int n)], .int 1⟩
def large := (Rationals.run (close (10^30))).answers
#guard large.count.value == some (some 2)
#guard large.min.value.map Rat.den == some (10^30)
#guard large.max.value.map Rat.den == some (10^30-1)

def check (a b : Int) : Bool :=
  let v := (Fraction.Term.div (.int a) (.int b)).eval
  match v with
  | none => b == 0
  | some x => b != 0 && x.num*b == a*(x.den : Int) && x.num.natAbs.gcd x.den == 1

def axis := (List.range 21).map (fun n => Int.ofNat n - 10)
#guard axis.all fun a => axis.all fun b => check a b

end ExactFractions

namespace Proportions

def without (k : Rat) : Ratio.Formula :=
  .ratio (some 1) (some (-k)) (some 1) (some (-k)) (some 1)
def punctured : Ratios.Input := ⟨.both (without 0) (without (1/3)), some 100000⟩
def shifted : Steps Rat (Int × Rat) :=
  .thenDo (.thenDo (.thenDo .start (.define Rat.num)) .swap) (.first (.reflect 10))
def solved := shifted.solve (Ratios.run punctured)
example : Verified (shifted.design (Ratios.reference punctured)) solved :=
  (Ratios.composable.2 punctured _ shifted).1
#guard solved.answers.one.value.isSome
#guard solved.answers.unique.value.isNone
#guard solved.answers.all.value.isSome
#guard solved.answers.count.value == some none
#guard solved.answers.min.value.isNone
#guard solved.answers.max.value.isNone
#guard solved.answers.prove.value.isNone
#guard (match solved.answers.classify.value with | some .unbounded => true | _ => false)
#guard punctured.formula.space.exceptions.values.length == 2

def point (x : Rat) : Ratio.Formula :=
  .ratio (some 1) (some 0) (some 0) (some 1) (some x)
def many := (Ratios.run ⟨.either (point (3/7)) (.either (point (2/5)) (point (6/14))),
  some (2/5)⟩).answers
#guard many.count.value == some (some 2)
#guard many.min.value == some (Rat.mk' 2 5)
#guard many.max.value == some (Rat.mk' 3 7)
#guard many.prove.value.isNone
#guard (Ratios.run ⟨.both (point 0) (without 0),none⟩).answers.one.value.isNone
#guard (Ratios.run ⟨.either (point 0) (without 0),none⟩).answers.prove.value.isNone

-- Compare the normalized solution set with integer cross products while
-- independently retaining the denominator condition.
def grid (a b c d r : Int) : Bool :=
  let e := Ratio.Formula.ratio (some a) (some b) (some c) (some d) (some r)
  let s := e.space
  ([-3,-1,0,1,3] : List Int).all fun k =>
    let x := Rat.ofInt k / 2
    let hit := s.outside != s.exceptions.values.contains x
    hit == decide (c*k+2*d ≠ 0 ∧ a*k+2*b = r*(c*k+2*d))

def axis : List Int := [-1,0,1]
#guard axis.all fun a => axis.all fun b => axis.all fun c => axis.all fun d =>
  axis.all fun r => grid a b c d r

end Proportions

namespace Weighted

def a : Probability.Event := fun i => i == 0 || i == 1
def b : Probability.Event := fun i => i == 0 || i == 2
def slice : Probability.Event := fun i => i < 4
def sample : Events.Input :=
  ⟨[some (1/3),some (2/3),some (1/6),some (1/3),some 1,some 0],
    [.chance a slice, .chance a Probability.whole, .independent a b Probability.whole,
      .independent a b slice, .chance b (fun i => i == 5)], some (2/3)⟩
def decorate : Steps Rat (Int × Rat) :=
  .thenDo (.thenDo (.thenDo .start (.define Rat.num)) .swap) (.first (.reflect 5))
def result := decorate.solve (Events.run sample)
example : Verified (decorate.design (Events.reference sample)) result :=
  (Events.composable.2 sample _ decorate).1
#guard Probability.reading sample.weights sample.queries ==
  [some (2/3),some (2/5),some 0,some 1,none]
#guard result.answers.one.value == some (3, Rat.mk' 2 3)
#guard result.answers.unique.value.isNone
#guard result.answers.count.value == some (some 4)
#guard result.answers.min.value == some (5,0)
#guard result.answers.max.value == some (4,1)
#guard result.answers.prove.value.isNone
#guard result.answers.all.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)
#guard (Events.run {sample with weights := []}).answers.count.value == some (some 0)
#guard (Events.run {sample with weights := [none,some 1]}).answers.one.value.isNone
#guard (Events.run {sample with weights := [some 1,some (-1/2)]}).answers.one.value.isNone
#guard (Events.run {sample with bound := none}).answers.prove.value.isNone
#guard (Events.run ⟨List.replicate 257 (some 1), [.chance a Probability.whole],
  some (2/257)⟩).answers.unique.value == some (Rat.mk' 2 257)

end Weighted

namespace Population

def x : Moment.Column := [some (1/2), some (2/3), none]
def y : Moment.Column := [some (-2/3), some (1/5), some 100]
def sample : Moments.Input :=
  ⟨[some (1/3), some (2/3), some 0],
    [.expectation x, .variance x, .covariance x y, .covariance y x, .covariance x x],
    some (11/18)⟩
def decorate : Steps Rat (Int × Rat) :=
  .thenDo (.thenDo (.thenDo .start (.define Rat.num)) .swap) (.first (.reflect 20))
def result := decorate.solve (Moments.run sample)
example : Verified (decorate.design (Moments.reference sample)) result :=
  (Moments.composable.2 sample _ decorate).1
#guard Moment.reading sample.weights sample.queries ==
  [some (11/18),some (1/162),some (13/405),some (13/405),some (1/162)]
#guard result.answers.one.value == some (9, Rat.mk' 11 18)
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 3)
#guard result.answers.min.value == some (19, Rat.mk' 1 162)
#guard result.answers.max.value == some (9, Rat.mk' 11 18)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)
#guard (Moments.run {sample with weights := [some 1,some 1,some 1]}).answers.one.value.isNone
#guard (Moments.run {sample with weights := [some 1,some 1]}).answers.one.value.isNone
#guard (Moments.run {sample with weights := [some 0,some 0,some 0]}).answers.one.value.isNone
#guard (Moments.run {sample with weights := [some 1,none,some 0]}).answers.one.value.isNone
#guard (Moments.run {sample with bound := none}).answers.prove.value.isNone
#guard (Moments.run ⟨List.replicate 129 (some 1),
  [.variance (List.replicate 129 (some 42))], some 0⟩).answers.unique.value == some 0

end Population

namespace LeastSquares

def tied : Regressions.Input :=
  ⟨[some 1,some 3], [some 2,some 2], [some 1,some 5],
    [.slope,.intercept,.predict (some 0),.predict (some 2),.residual (some 2) (some 1),
      .mse,.rss,.rsquared], some 11⟩

-- All minimizing lines pass through (2,4). The slope, intercept and
-- prediction at zero differ between minimizers and cannot be released.
#guard Regression.reading tied.weights tied.x tied.y tied.queries ==
  [none,none,none,some 4,some (-3),some 3,some 12,some 0]
def decorate : Steps Rat (Int × Rat) :=
  .thenDo (.thenDo (.thenDo .start (.define Rat.num)) .swap) (.first (.reflect 20))
def result := decorate.solve (Regressions.run tied)
example : Verified (decorate.design (Regressions.reference tied)) result :=
  (Regressions.composable.2 tied _ decorate).1
#guard result.answers.one.value == some (16,4)
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 5)
#guard result.answers.min.value == some (23,-3)
#guard result.answers.max.value == some (8,12)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)
#guard (Regressions.run {tied with weights := [some 0,some 0]}).answers.one.value.isNone
#guard (Regressions.run {tied with weights := [some 1]}).answers.one.value.isNone
#guard (Regressions.run {tied with x := [none,some 2]}).answers.one.value.isNone
#guard (Regressions.run {tied with bound := none}).answers.prove.value.isNone
#guard (Regressions.run {tied with x := [some 0,some 0], queries := [.intercept]}).answers.unique.value == some 4
#guard (Regressions.run {tied with y := [some 1,some 1], queries := [.rsquared]}).answers.one.value.isNone
#guard (Regressions.run ⟨List.replicate 129 (some 1), List.replicate 129 (some 7),
    List.replicate 129 (some 4), [.predict (some 7)], some 4⟩).answers.unique.value == some 4

end LeastSquares

namespace Sampling

def fair : Estimation.Design := .sample [some 1,some 1] [some 0,some 1]
def means : Estimators.Input := ⟨.average 2 fair, [.support], some (1/2)⟩
def decorate : Steps Rat (Nat × Rat) :=
  .thenDo (.thenDo .start (.define Rat.den)) .swap
def result := decorate.solve (Estimators.run means)
example : Verified (decorate.design (Estimators.reference means)) result :=
  (Estimators.composable.2 means _ decorate).1
#guard result.answers.one.value == some (1,0)
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 3)
#guard result.answers.min.value == some (1,0)
#guard result.answers.max.value == some (1,1)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

def statistics : List Estimation.Query :=
  [.support,.mass (some (1/2)),.cdf (some (1/2)),.expectation,.variance,
    .bias (some 1),.mse (some 1),.mae (some 1),.mass none]
#guard Estimation.reading means.design statistics ==
  [some 0,some (1/2),some 1,some (1/2),some (3/4),some (1/2),some (1/8),
   some (-1/2),some (3/8),some (1/2),none]
#guard Estimation.solve means.design statistics == Estimation.reading means.design statistics
#guard Estimation.solve (.map (fun x => x * x) (.join (· - ·) fair fair)) [.mass (some 1)] ==
  [some (1/2)]
#guard Estimation.solve (.sample [some 1] [none,some 3]) [.expectation] == []
#guard Estimation.solve (.average 0 fair) [.support,.mass (some 0)] == []
#guard (Estimation.Design.average 32 fair).run.length == 33
#guard Estimation.solve (.average 32 fair) [.mass (some (1/2))] == [some (300540195/2147483648)]

end Sampling
