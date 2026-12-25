import Problema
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
def puncturedFormula : Ratio.Formula := .both (without 0) (without (1/3))
def punctured : Ratios.Input := .formula puncturedFormula (some 100000)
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
#guard puncturedFormula.space.exceptions.values.length == 2

def point (x : Rat) : Ratio.Formula :=
  .ratio (some 1) (some 0) (some 0) (some 1) (some x)
def many := (Ratios.run (.formula (.either (point (3/7)) (.either (point (2/5)) (point (6/14))))
  (some (2/5)))).answers
#guard many.count.value == some (some 2)
#guard many.min.value == some (Rat.mk' 2 5)
#guard many.max.value == some (Rat.mk' 3 7)
#guard many.prove.value.isNone
#guard (Ratios.run (.formula (.both (point 0) (without 0)) none)).answers.one.value.isNone
#guard (Ratios.run (.formula (.either (point 0) (without 0)) none)).answers.prove.value.isNone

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

def weights : Moment.Column := [some 1,some 3]
def xs : Moment.Column := [some 2,some 2]
def ys : Moment.Column := [some 1,some 5]
def queries : List Regression.Query :=
  [.slope,.intercept,.predict (some 0),.predict (some 2),.residual (some 2) (some 1),
    .mse,.rss,.rsquared]
def tied : Regressions.Input := .line weights xs ys queries (some 11)

-- All minimizing lines pass through (2,4). The slope, intercept and
-- prediction at zero differ between minimizers and cannot be released.
#guard Regression.reading weights xs ys queries ==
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
#guard (Regressions.run (.line [some 0,some 0] xs ys queries (some 11))).answers.one.value.isNone
#guard (Regressions.run (.line [some 1] xs ys queries (some 11))).answers.one.value.isNone
#guard (Regressions.run (.line weights [none,some 2] ys queries (some 11))).answers.one.value.isNone
#guard (Regressions.run (.line weights xs ys queries none)).answers.prove.value.isNone
#guard (Regressions.run (.line weights [some 0,some 0] ys [.intercept] (some 11))).answers.unique.value == some 4
#guard (Regressions.run (.line weights xs [some 1,some 1] [.rsquared] (some 11))).answers.one.value.isNone
#guard (Regressions.run (.line (List.replicate 129 (some 1)) (List.replicate 129 (some 7))
    (List.replicate 129 (some 4)) [.predict (some 7)] (some 4))).answers.unique.value == some 4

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

namespace FiniteInference
open Problema Problema.Standard

def null : Inference.Model := ⟨some 0,.sample [some 1,some 2,some 1] [some (-2),some 0,some 2]⟩
def other : Inference.Model := ⟨some (1/2),.sample [some 1,some 3] [some 2,some 0]⟩
def input : Inferences.Input :=
  ⟨Inference.twosided,some (1/2),[null,other],[.size 0,.power 0 1,.beta 0 1],some (1/2)⟩
def annotate : Steps Rat (Nat × Rat) :=
  .thenDo (.thenDo .start (.define Rat.den)) .swap
def result := annotate.solve (Inferences.run input)
example : Verified (annotate.design (Inferences.reference input)) result :=
  (Inferences.composable.2 input _ annotate).1
#guard result.answers.one.value == some (2,Rat.mk' 1 2)
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 3)
#guard result.answers.min.value == some (4,Rat.mk' 1 4)
#guard result.answers.max.value == some (4,Rat.mk' 3 4)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

def reports : List Inference.Query :=
  [.pvalue 0 (some 2),.reject 0 (some (-2)),.confidence (some 1),.interval (some 2),.size 3]
#guard Inference.reading input.score input.level input.models reports ==
  [some (1/2),some 1,some (1/2),none,none,none]
#guard Inference.solve input.score input.level input.models reports ==
  Inference.reading input.score input.level input.models reports
#guard (Inferences.run {input with level := none}).answers.one.value.isNone
#guard (Inferences.run {input with level := some (3/2)}).answers.one.value.isNone
#guard (Inferences.run {input with models := [{null with label := none}]}).answers.one.value.isNone
#guard Inference.solve (fun t x => x * t) (some 0) [null] [.pvalue 0 (some 50)] == [some 1]
#guard Inference.solve Inference.upper (some 0) [null,other] [.interval (some 1)] == [some 0,some (1/2)]

end FiniteInference

namespace GridSums
open Problema Problema.Standard

def sample : Summations.Input :=
  ⟨[(4,some (.grid 1 1 (-1/2) [0,1])), (4,some (.grid 1 1 0 [0,1])),
    (5,some (.delta fun i => (i : Rat)^2)), (5,some (.grid 0 1 1 [1,2])), (0,none)], some 1⟩
def decorate : Steps Rat (Nat × Rat) :=
  .thenDo (.thenDo .start (.define Rat.den)) .swap
def result := decorate.solve (Summations.run sample)
example : Verified (decorate.design (Summations.reference sample)) result :=
  (Summations.composable.2 sample _ decorate).1
#guard Summation.reading sample.queries == [some (1/4),some 1,some 25,some 25,none]
#guard Summation.reading sample.queries == Summation.solve sample.queries
#guard result.answers.one.value == some (4,1/4)
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 3)
#guard result.answers.min.value == some (4,1/4)
#guard result.answers.max.value == some (1,25)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)
#guard Summation.solve [(10^30,some (.grid 1 2 1 [0,1]))] == [some ((10 : Rat)^60)]
#guard Summation.solve [(128,some (.grid 1 0 2 [1]))] == [some ((2 : Rat)^128-1)]
#guard Summation.solve [(0,some (.grid 1 0 0 [1]))] == [some 0]
#guard Summation.solve [(5,some (.grid 0 1 1 (List.replicate 14 0 ++ [1])))] ==
  [some ((1 : Rat)^14 + (2 : Rat)^14 + (3 : Rat)^14 + (4 : Rat)^14)]

end GridSums

namespace CoordinateTest
open Problema Problema.Standard

def origin : Option Coordinate.Point := some (0,0)
def u : Option Coordinate.Point := some (4,0)
def v : Option Coordinate.Point := some (0,3)
def center : Coordinate.Construction :=
  .intersection (Coordinate.bisector origin u) (Coordinate.bisector origin v)
def triangle : Coordinates.Input :=
  ⟨[.abscissa center,.ordinate center,.distancesquared center (.given origin),
    .incident center (Coordinate.through u v),.oncircle center (.given u) (some (25/4)),
    .distancesquared center (.midpoint u v)], some 6⟩

-- A right triangle's circumcenter lies at the midpoint of the hypotenuse.
#guard Coordinate.reading triangle.queries == [some 2,some (3/2),some (25/4),some 1,some 1,some 0]
#guard Coordinate.solve triangle.queries == Coordinate.reading triangle.queries
def decorate : Steps Rat (Int × Rat) :=
  .thenDo (.thenDo (.thenDo .start (.define Rat.num)) .swap) (.first (.reflect 20))
def result := decorate.solve (Coordinates.run triangle)
example : Verified (decorate.design (Coordinates.reference triangle)) result :=
  (Coordinates.composable.2 triangle _ decorate).1
#guard result.answers.one.value == some (18,2)
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 5)
#guard result.answers.min.value == some (20,0)
#guard result.answers.max.value == some (-5,Rat.mk' 25 4)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

def plane := Coordinate.through u u
def emptyLocus := Coordinate.radical origin (some 0) origin (some 1)
def vertical := Coordinate.through origin v
#guard Coordinate.solve [.incident (.given u) plane,.incident (.given u) emptyLocus,
  .abscissa (.foot u plane),.abscissa (.foot u emptyLocus),.abscissa (.foot u vertical),
  .abscissa (.intersection vertical vertical),.abscissa (.intersection vertical plane),
  .incident (.given none) vertical,.incident (.given u) none] ==
  [some 1,some 0,some 4,none,some 0,none,none,none,none]
#guard (Coordinates.run ⟨List.replicate 129 (.ordinate center),none⟩).answers.unique.value ==
  some (Rat.mk' 3 2)

end CoordinateTest

namespace MatrixChecks

open Problema Problema.Standard

def a := Matrix.Expr.literal 2 2 [[some 1,some 1],[some 0,some 4]]
def b := Matrix.Expr.literal 2 1 [[some 2],[some 2]]
def system : Matrices.Input :=
  ⟨[.entries (.mul (.inverse a) b)], some 1⟩
def decorate : Steps Rat (Nat × Rat) :=
  .thenDo (.thenDo .start (.define Rat.den)) .swap
def result := decorate.solve (Matrices.run system)
example : Verified (decorate.design (Matrices.reference system)) result :=
  (Matrices.composable.2 system _ decorate).1
#guard result.answers.one.value == some (2,3/2)
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 2)
#guard result.answers.min.value == some (2,1/2)
#guard result.answers.max.value == some (2,3/2)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

def c := Matrix.Expr.literal 3 3 [[some 0,some 1,some 0],[some 2,some 0,some 1],
                                 [some 0,some 3,some 4]]
def singular := Matrix.Expr.literal 2 2 [[some 1,some 2],[some 2,some 4]]
#guard Matrix.solve [.determinant c, .entries (.mul c (.inverse c))] ==
  [some (-8), some 1,some 0,some 0, some 0,some 1,some 0, some 0,some 0,some 1]
#guard Matrix.solve [.trace (.inverse singular), .determinant singular,
  .trace (.power singular 0)] == [none, some 0, some 2]
#guard Matrix.solve [.trace (.literal 2 2 [[some 0],[some 1]]),
  .trace (.power (.literal 1 1 [[none]]) 0)] == [none, none]
#guard Matrix.solve [.trace (.power (.unit 9) 1000), .determinant (.unit 0)] ==
  [some 9,some 1]
-- Orders above three: an independent expansion gives -89. The last row of
-- the singular table is the sum of the first three.
def d := Matrix.Expr.literal 5 5 [[some 2,some 0,some 1,some 3,some 0],
  [some 1,some 1,some 0,some 2,some 1],[some 0,some 3,some 1,some 1,some 2],
  [some 4,some 1,some 2,some 0,some 1],[some 1,some 0,some 0,some 1,some 3]]
def flat := Matrix.Expr.literal 4 4 [[some 1,some 2,some 0,some 1],[some 0,some 1,some 1,some 2],
  [some 3,some 1,some 2,some 0],[some 4,some 4,some 3,some 3]]
#guard Matrix.solve [.determinant d, .trace (.mul (.inverse d) d), .trace (.mul d (.inverse d))] ==
  [some (-89), some 5, some 5]
#guard Matrix.solve [.trace (.inverse flat), .determinant flat] == [none, some 0]
#guard Matrix.solve [.determinant (.scale (some 2) (.unit 8)),
  .trace (.inverse (.scale (some 2) (.unit 8)))] == [some 256, some 4]

end MatrixChecks

namespace PolynomialChecks
open Problema Problema.Standard

def u : Polynomial.Expr 2 := .monomial ⟨[1,0], by decide⟩
def v : Polynomial.Expr 2 := .monomial ⟨[0,1], by decide⟩
def factored := (u.add v).mul (u.sub v)
def expanded := (u.pow 2).sub (v.pow 2)
def input : Polynomials.Input :=
  ⟨2, some factored, [.coefficient ⟨[1,1], by decide⟩, .identity (some expanded),
    .evaluate [some 0,some (1/2)]], some 0⟩
def attach : Steps Rat (Nat × Rat) := .thenDo (.thenDo .start (.define Rat.den)) .swap
def result := attach.solve (Polynomials.run input)
example : Verified (attach.design (Polynomials.reference input)) result :=
  (Polynomials.composable.2 input _ attach).1
#guard result.answers.one.value == some (1,0)
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 3)
#guard result.answers.min.value == some (4,-1/4)
#guard result.answers.max.value == some (1,1)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

#guard Polynomial.reading 2 (some factored) input.queries == [some 0,some 1,some (-1/4)]
#guard Polynomial.solve 2 (some factored) [.coefficients,.identity none] ==
  [some (-1),some 1,none]
#guard Polynomial.solve 2 (some (factored.sub expanded)) [.coefficients] == []
#guard Polynomial.solve 2 (some ((u.add v).pow 32)) [.coefficient ⟨[16,16], by decide⟩] ==
  [some 601080390]

end PolynomialChecks

namespace RecurrenceChecks
open Problema Problema.Standard

-- The two last observations of x_{n+1} = 1 - x_n / 2 coincide.
def sample : Recurrences.Input :=
  ⟨[some 0], [[some 1, some (-1/2)]],
    [(0,[some 0,some 1]), (2,[some 0,some 1]), (3,[some 0,some 1]),
      (2,[some 1,some (-1/2)]), (4,[none,some 0])], some (3/4)⟩
def decorate : Steps Rat (Int × Rat) :=
  .thenDo (.thenDo (.thenDo .start (.define Rat.num)) .swap) (.first (.reflect 7))
def result := decorate.solve (Recurrences.run sample)

example : Verified (decorate.design (Recurrences.reference sample)) result :=
  (Recurrences.composable.2 sample _ decorate).1
#guard Recurrence.reading sample.initial sample.rows sample.queries ==
  [some 0,some (1/2),some (3/4),some (3/4),none]
#guard result.answers.one.value == some (7,0)
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 3)
#guard result.answers.min.value == some (7,0)
#guard result.answers.max.value == some (4, Rat.mk' 3 4)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)
#guard (Recurrences.run {sample with initial := [none]}).answers.one.value.isNone
#guard (Recurrences.run {sample with rows := [[some 1,none]]}).answers.one.value.isNone
#guard (Recurrences.run {sample with bound := none}).answers.prove.value.isNone
#guard Recurrence.jump [[1,1]] [0] (10^50) == [(10 : Rat)^50]

end RecurrenceChecks

namespace SieveTests
open Problema Problema.Standard

def sample : Counts.Input :=
  ⟨some 3, [[some 0,some 0],[some 0],[some 1,some 9]],
    [⟨.words,2,some 0⟩,⟨.words,2,some 1⟩,⟨.words,2,some 2⟩,⟨.words,2,some 3⟩,
      ⟨.injections,2,some 3⟩,⟨.words,2,some (1/2)⟩], some 2⟩
def decorate : Steps Rat (Int × Rat) :=
  .thenDo (.thenDo (.thenDo .start (.define Rat.num)) .swap) (.first (.reflect 5))
def result := decorate.solve (Counts.run sample)
example : Verified (decorate.design (Counts.reference sample)) result :=
  (Counts.composable.2 sample _ decorate).1
#guard Counting.reading sample.alphabet sample.labels sample.queries ==
  [some 1,some 3,some 3,some 2,some 2,none]
#guard Counting.solve sample.alphabet sample.labels sample.queries ==
  Counting.reading sample.alphabet sample.labels sample.queries
#guard result.answers.one.value == some (4,1)
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 3)
#guard result.answers.min.value == some (4,1)
#guard result.answers.max.value == some (2,3)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)
#guard (Counts.run {sample with alphabet := some (1/2)}).answers.one.value.isNone
#guard (Counts.run {sample with labels := [[none]]}).answers.one.value.isNone
#guard Counting.countHits .words 0 0 [[]] 0 == 1
#guard Counting.countHits .injections 3 4 [] 0 == 0
#guard Counting.countHits .words 3 4 [[0],[1],[2]] 3 == 36
#guard Counting.countHits .injections 3 3 [[0],[1],[2]] 3 == 6
#guard Counting.countHits .words (10^30) 16 [[0],[10^30-1]] 2 ==
  (10^30)^16 + (10^30-2)^16 - 2*(10^30-1)^16

end SieveTests

namespace GeneratingTests
open Problema Problema.Standard

def geometric (n : Rat) : GeneratingFunctions.Input :=
  ⟨.div (.series [some 1]) (.series [some n,some (-1)]), [0,1,2], some (1/2)⟩
def mark : Steps Rat (Rat × Int) :=
  .thenDo (.thenDo .start (.define Rat.num)) (.shear (fun q => q.den))
def result (n : Rat) := mark.solve (GeneratingFunctions.run (geometric n))

example (n : Rat) : Verified (mark.design (GeneratingFunctions.reference (geometric n))) (result n) :=
  (GeneratingFunctions.composable.2 (geometric n) _ mark).1
#guard (result 0).answers.one.value.isNone
#guard (result 0).answers.prove.value.isSome
#guard (result 1).answers.unique.value == some (1,2)
#guard (result 1).answers.prove.value.isNone
#guard (result 2).answers.one.value.isSome
#guard (result 2).answers.unique.value.isNone
#guard (result 2).answers.all.value.isSome
#guard (result 2).answers.count.value == some (some 3)
#guard (result 2).answers.min.value == some (Rat.mk' 1 8,9)
#guard (result 2).answers.max.value == some (Rat.mk' 1 2,3)
#guard (result 2).answers.prove.value.isSome
#guard (match (result 2).answers.classify.value with | some .boundedMany => true | _ => false)

-- Beyond the CLI degree bound, the same recurrence still counts tilings.
def tilings : Generating.Expr :=
  .div (.series [some 1]) (.series [some 1,some (-1),some (-1)])
#guard Generating.solve tilings [199] == [some 280571172992510140037611932413038677189525]
#guard Generating.solve (.pow (.series []) 0) [0,1] == [some 1,some 0]
#guard Generating.solve (.pow (.series [some 1,none]) 0) [0] == [none]
#guard Generating.solve (.div (.series [some 0]) (.series [some 0])) [0] == [none]

end GeneratingTests

namespace MixtureTests
open Problema Problema.Standard

def mixed : Distributions.Input :=
  ⟨[.atom (some 1) (some 0),.uniform (some 2) (some 0) (some 2),.atom (some 1) (some 1)],
    [.below (some 1),.cdf (some 1),.mass (some 1),.quantile (some (5/8))],some (3/4)⟩
def decorate : Steps Rat (Int × Rat) :=
  .thenDo (.thenDo (.thenDo .start (.define Rat.num)) .swap) (.first (.reflect 10))
def result := decorate.solve (Distributions.run mixed)
example : Verified (decorate.design (Distributions.reference mixed)) result :=
  (Distributions.composable.2 mixed _ decorate).1
#guard Distribution.reading mixed.components mixed.queries ==
  [some (1/2),some (3/4),some (1/4),some 1]
#guard result.answers.one.value == some (9, Rat.mk' 1 2)
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 4)
#guard result.answers.min.value == some (9, Rat.mk' 1 4)
#guard result.answers.max.value == some (9,1)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

-- At a plateau choose the first point reaching the target.
def separated : List Distribution.Component :=
  [.uniform (some 1) (some 2) (some 3),.uniform (some 1) (some (-2)) (some (-1))]
#guard Distribution.solve separated [.quantile (some (1/2)),.quantile (some (3/4)),
    .quantile (some 1),.quantile (some 0),.quantile none] ==
  [some (-1),some (5/2),some 3,none,none]
#guard Distribution.solve (.uniform (some 0) none none :: mixed.components) mixed.queries ==
  Distribution.reading mixed.components mixed.queries
#guard Distribution.solve (.uniform (some 1) none none :: mixed.components) mixed.queries == []
#guard Distribution.solve [.uniform (some 1) (some 0) (some 0)] mixed.queries == []
#guard Distribution.solve [.atom (some 0) (some 0)] mixed.queries == []

end MixtureTests

namespace TopologyTests

open Problema Problema.Standard

def generators : Topology.Family 3 := [Topology.points [0,1], Topology.points [1,2]]
def center : Topology.Selection 3 := .given (some (Topology.points [1]))
def target : Topology.Family 2 := [Topology.points [1]]
def sample : Topologies.Input :=
  ⟨3, generators,
    [.members (.neighborhood 0), .size (.closure center), .size (.boundary center),
     .isOpen center, .isClosed center, .basis generators, .basis (Topology.points [1] :: generators),
     .continuous 2 target [0,1,0].get, .continuous 2 target [1,0,1].get,
     .size (.interior (.closure center)), .size (.given none)], some 3⟩
def answers : List (Option Rat) := [some 0,some 1,some 3,some 2,some 1,some 0,some 0,some 1,
  some 1,some 0,some 3,none]
#guard Topology.reading sample.n sample.generators sample.queries == answers
#guard Topology.solve sample.n sample.generators sample.queries == answers
#guard Topology.solve 0 [] [.continuous 0 [] Fin.elim0, .basis []] == [some 1,some 1]
#guard Topology.solve 2 [] [.members (.neighborhood 0)] == [some 0,some 1]
#guard Topology.solve 2 [] [.size (.given (Topology.below (some 1) [some 2]))] == [none]

def decorate : Steps Rat (Int × Rat) := .thenDo (.thenDo .start (.define Rat.num)) .swap
def result := decorate.solve (Topologies.run sample)
example : Verified (decorate.design (Topologies.reference sample)) result :=
  (Topologies.composable.2 sample _ decorate).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 4)
#guard result.answers.min.value == some (0,0)
#guard result.answers.max.value == some (3,3)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end TopologyTests

namespace FieldSystemTests
open Problema Problema.Standard

-- Two free coordinates. The second row is redundant at b = 8.
def rows (b : Rat) : List LinearSystem.Column :=
  [[some 4,some 0,some 2,some 1],[some b,some 0,some 4,some 2]]
def sample (b : Rat) : FieldSystems.Input :=
  ⟨3,rows b,[.rank,.nullity,.consistent,.determined,.isFree 0,.isFree 1,.solution 1,
    .particular 1,.kernel 1 0,.kernel 2 1,.specified 1 [some 0,some 7,some 5]],some 2⟩
#guard LinearSystem.solve 3 (rows 8) (sample 8).queries ==
  [some 1,some 2,some 1,some 0,some 1,some 0,none,some 2,none,some (-1/2),some (-1/2)]
#guard LinearSystem.solve 3 (rows 7) (sample 7).queries ==
  [some 1,some 2,some 0,some 0,some 1,some 0,none,none,none,some (-1/2),none]
#guard LinearSystem.solve 0 [] [.rank,.nullity,.consistent,.determined] ==
  [some 0,some 0,some 1,some 1]
#guard LinearSystem.solve 20 [] [.nullity,.kernel 19 19,.particular 12] ==
  [some 20,some 1,some 0]

#guard (LinearSystem.compile 3 [⟨[0,2,1],4⟩]).expand 1 [3,0,5] [0,1,2] == [3,-1/2,5]

def decorate : Steps Rat (Int × Rat) := .thenDo (.thenDo .start (.define Rat.num)) .swap
def result := decorate.solve (FieldSystems.run (sample 8))
example : Verified (decorate.design (FieldSystems.reference (sample 8))) result :=
  (FieldSystems.composable.2 (sample 8) _ decorate).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 4)
#guard result.answers.min.value == some (-1,-1/2)
#guard result.answers.max.value == some (2,2)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end FieldSystemTests

namespace SubspaceTests
open Problema Problema.Standard

def point : Subspace.Column := [some 1,some 1,some 1]
def plane : Subspaces.Input :=
  ⟨3, [[some 1,some 1,some 0],[some 1,some 0,some 1],[some 2,some 1,some 1]],
    [.dimension, .independent, .basis 1 1, .basis 2 0, .contains point,
     .perpendicular [some 1,some (-1),some (-1)], .project point 0, .residual point 0,
     .distancesq point, .contains [none, some 0,some 0]], some 2⟩
#guard Subspace.solve plane.n plane.generators plane.queries ==
  [some 2,some 0,some (-1/2),none,some 0,some 1,some (4/3),some (-1/3),some (1/3),none]
#guard Subspace.solve 0 [] [.dimension,.independent,.contains [],.distancesq []] ==
  [some 0,some 1,some 1,some 0]
#guard Subspace.solve 1 [[none]] [.dimension] == []
#guard Subspace.solve 2 [[some 1]] [.dimension] == []

def mark : Steps Rat (Int × Rat) := .thenDo (.thenDo .start (.define Rat.num)) .swap
def result := mark.solve (Subspaces.run plane)
example : Verified (mark.design (Subspaces.reference plane)) result :=
  (Subspaces.composable.2 plane _ mark).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 7)
#guard result.answers.min.value == some (-1, Rat.mk' (-1) 2)
#guard result.answers.max.value == some (2,2)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end SubspaceTests

namespace SpectralChecks

open Problema Problema.Standard

def rows := [[some (0 : Rat),some (1/2)],[some 2,some 0]]
def system : Spectra.Input :=
  ⟨rows, [.projector (some (-1)) 0 1, .projector (some 1) 0 1], some (1/4)⟩
def decorate : Steps Rat (Nat × Rat) :=
  .thenDo (.thenDo .start (.define Rat.den)) .swap
def result := decorate.solve (Spectra.run system)
example : Verified (decorate.design (Spectra.reference system)) result :=
  (Spectra.composable.2 system _ decorate).1
#guard result.answers.one.value == some (4,-1/4)
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 2)
#guard result.answers.min.value == some (4,-1/4)
#guard result.answers.max.value == some (4,1/4)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

#guard Spectrum.solve rows [.eigenvalues,.eigenpair (some 1) (some 1) (some 2),
  .eigenvector (some (-1)) 0,.diagonal 1,.basis 1 0,.projector (some 0) 0 0] ==
  [some (-1),some 1,some 1,some (1/2),some 1,some (-1),none]
#guard Spectrum.solve [[some 0,some 1],[some 0,some 0]]
  [.diagonalizable,.eigenvector (some 0) 0,.basis 0 0,.projector (some 0) 0 0] ==
  [some 0,some 1,none,none]
#guard Spectrum.solve [[some 0,some 0],[some 0,some 0]]
  [.diagonalizable,.eigenpair (some 0) (some 0) (some 0),.basis 1 1,.projector (some 0) 0 0] ==
  [some 1,some 0,some 1,some 1]
#guard Spectrum.solve [[some 1,none],[some 2,some 3]] [.diagonalizable] == []
#guard Spectrum.solve [[some 1,some 0],[some 2]] [.diagonalizable] == []

end SpectralChecks

namespace FactorTests

open Problema Problema.Standard

def squared : Factors.Column := [some 2,some (-4),some 2,some 0]
def sample : Factorizations.Input :=
  ⟨[some 2,some (-3),some 0,some 1],
    [.multiplicity (some 1), .quotient squared 1, .remainder squared 0, .divisible squared,
     .residue (some 2), .reconstruct [squared,[some 1,some (1/2)]], .reconstruct [squared],
     .quotient [some 0] 1, .reconstruct [[none]], .multiplicity none], some 2⟩
def expected : List (Option Rat) :=
  [some 2,some (1/2),some 0,some 1,some 4,some 1,some 0,none,none,none]
#guard Factors.solve sample.polynomial sample.queries == expected
example : Factors.reading sample.polynomial sample.queries = expected := by
  rw [Factors.exact]
  decide +kernel

def annotate : Steps Rat (Nat × Rat) :=
  .thenDo (.thenDo .start (.define Rat.den)) .swap
def result := annotate.solve (Factorizations.run sample)
example : Verified (annotate.design (Factorizations.reference sample)) result :=
  (Factorizations.composable.2 sample _ annotate).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 5)
#guard result.answers.min.value == some (1,0)
#guard result.answers.max.value == some (1,4)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

#guard Factors.solve [] [.multiplicity (some 0),.divisible squared,.residue (some 1)] ==
  [none,some 1,some 0]
#guard Factors.solve [some 1] [.reconstruct [], .remainder [some 1] 0] == [some 1,some 0]
#guard Factors.solve [none] sample.queries == []
#guard Factors.solve (List.replicate 40 (some 0) ++ [some 1]) [.multiplicity (some 0)] ==
  [some 40]

end FactorTests

namespace PolynomialRootChecks
open Problema Problema.Standard

def quartic : List (Option Rat) := [some 1,some 0,some (-5),some 0,some 4]
def sample : PolynomialRoots.Input :=
  ⟨[(.rational,quartic),(.integral,quartic),(.rational,[some 0,some 0,some 1])],some (1/2)⟩
def decorate : Steps Rat (Nat × Rat) :=
  .thenDo (.thenDo .start (.define Rat.den)) .swap
def result := decorate.solve (PolynomialRoots.run sample)
example : Verified (decorate.design (PolynomialRoots.reference sample)) result :=
  (PolynomialRoots.composable.2 sample _ decorate).1
#guard PolynomialRoot.reading sample.queries == PolynomialRoot.solve sample.queries
#guard PolynomialRoot.solve [(.integral,quartic)] == [some 1,some (-1)]
#guard PolynomialRoot.solve [(.rational,quartic)] ==
  [some 1,some (-1),some (1/2),some (-1/2)]
#guard PolynomialRoot.solve [(.infinite,[]),(.infinite,[some 0]),(.infinite,[some 3]),
    (.infinite,[none]),(.rational,[some 0])] == [some 1,some 1,some 0]
#guard result.answers.one.value == some (2,1/2)
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 5)
#guard result.answers.min.value == some (1,-1)
#guard result.answers.max.value == some (1,1)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end PolynomialRootChecks

namespace OrbitTests
open Problema Problema.Standard

def necklace : Symmetry.Query := .ring .necklaces 3 (some 3)
def bracelet : Symmetry.Query := .ring .bracelets 3 (some 3)
def sample : Orbits.Input :=
  ⟨[necklace,bracelet,.add necklace bracelet,.mul necklace bracelet,
    .mul (.ring .necklaces 0 none) bracelet,.ring .bracelets 2 (some (1/2))], some 110⟩
def expected : List (Option Rat) := [some 11,some 10,some 21,some 110,none,none]
#guard Symmetry.reading sample.queries == expected
#guard Symmetry.solve sample.queries == expected
#guard Symmetry.solve [.ring .bracelets 0 (some 0),.ring .necklaces 1 (some 0)] ==
  [some 1,some 0]
#guard Symmetry.count .necklaces 256 2 > 2^248

def shift : Steps Rat (Int × Rat) :=
  .thenDo (.thenDo (.thenDo .start (.define Rat.num)) .swap) (.first (.reflect 110))
def result := shift.solve (Orbits.run sample)
example : Verified (shift.design (Orbits.reference sample)) result :=
  (Orbits.composable.2 sample _ shift).1
#guard result.answers.one.value == some (99,11)
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 4)
#guard result.answers.min.value == some (100,10)
#guard result.answers.max.value == some (0,110)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end OrbitTests

namespace ComponentTests

open Problema Problema.Standard

def generators : Topology.Family 3 := [Topology.points [0,1],Topology.points [1,2]]
def endpoints : Connectivity.Input :=
  ⟨3,generators,some (Topology.points [0,2]),
    [.connected,.same 0 2,.same 1 1,.component 1,.component 2,.representatives,
     .sizes,.count,.clopen (Topology.points [0]),.clopen (Topology.points [1]),.clopencount],some 4⟩
def answers : List (Option Rat) :=
  [some 0,some 0,some 0,some 2,some 0,some 2,some 1,some 1,some 2,some 1,some 0,some 4]
#guard Connected.reading 3 generators endpoints.subspace endpoints.queries == answers
#guard Connected.solve 3 generators endpoints.subspace endpoints.queries == answers
#guard Connected.solve 3 generators (some (fun _ => true))
  [.same 0 2,.sizes,.count,.clopencount] == [some 1,some 3,some 1,some 2]
#guard Connected.solve 0 [] (some Fin.elim0) [.connected,.count,.clopencount] ==
  [some 1,some 0,some 1]
#guard Connected.solve 0 [] none [.connected,.count,.clopencount] == []

def decorate : Steps Rat (Int × Rat) := .thenDo (.thenDo .start (.define Rat.num)) .swap
def result := decorate.solve (Connectivity.run endpoints)
example : Verified (decorate.design (Connectivity.reference endpoints)) result :=
  (Connectivity.composable.2 endpoints _ decorate).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 4)
#guard result.answers.min.value == some (0,0)
#guard result.answers.max.value == some (4,4)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end ComponentTests

namespace HomeomorphismTests

open Problema Problema.Standard

def s : Topology.Family 3 := [Topology.points [0,1], Topology.points [1,2]]
def t : Topology.Family 3 := [Topology.points [0,2], Topology.points [0,1]]
def sample : Homeomorphisms.Input :=
  ⟨3, some s, [.homeomorphic 3 (some t), .images 3 (some t) 0,
    .check 3 (some t) [1,0,2].get, .check 3 (some []) [1,0,2].get,
    .check 3 (some t) [1,0,1].get, .kolmogorov, .profile, .frequency (some 2),
    .homeomorphic 0 (some []), .frequency none, .homeomorphic 3 none], some 2⟩

#guard Homeomorphism.solve sample.n sample.generators sample.queries ==
  [some 1, some 1, some 2, some 1, some 0, some 0, some 1, some 2,
   some 1, some 2, some 2, some 0, none, none]
#guard Homeomorphism.solve 0 (some [])
  [.homeomorphic 0 (some []), .check 0 (some []) Fin.elim0, .kolmogorov] ==
  [some 1, some 1, some 1]
#guard Homeomorphism.solve 2 (some []) [.kolmogorov, .images 2 (some []) 1] ==
  [some 0, some 0, some 1]
#guard Homeomorphism.solve 2 none [.frequency (some 1), .kolmogorov] == []

def decorate : Steps Rat (Int × Rat) := .thenDo (.thenDo .start (.define Rat.num)) .swap
def result := decorate.solve (Homeomorphisms.run sample)
example : Verified (decorate.design (Homeomorphisms.reference sample)) result :=
  (Homeomorphisms.composable.2 sample _ decorate).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 3)
#guard result.answers.min.value == some (0,0)
#guard result.answers.max.value == some (2,2)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end HomeomorphismTests

namespace FirstOrderTests

open Problema Problema.Standard

-- In a serial relation every point has a successor. Only some serial
-- relations have a common successor, and no particular one is forced.
def serial : Quantified.Formula 2 [2] 0 := .univ (.ex (.atom ⟨0,of_decide_eq_true rfl⟩ [.bound 1,.bound 0] rfl))
def common : Quantified.Formula 2 [2] 1 := .univ (.atom ⟨0,of_decide_eq_true rfl⟩ [.bound 0,.bound 1] rfl)
def sample : FirstOrder.Input :=
  ⟨2,[⟨2,[.hole,.hole,.hole,.hole],rfl⟩],[serial],
    [.models (.neg (.ex common)), .number (.literal true), .entails (.ex common),
     .possible (.ex common), .witnesses common, .forced common],some 9⟩

#guard Quantified.solve sample.n sample.tables sample.theory sample.queries ==
  [some 6,some 9,some 9,some 0,some 1,some 0,some 1]
#guard Quantified.solve 0 [] [] [.possible (.ex (.literal true)),
  .entails (.univ (.literal false))] == [some 0,some 1]
#guard Quantified.solve 1 [] [.literal false] [.forced (.literal false),
  .witnesses (.literal true),.number (.literal true)] == [some 0,some 0]
#guard Quantified.solve 0 [⟨0,[.fixed none],rfl⟩] [] [.entails (.literal true)] == []

def decorate : Steps Rat (Int × Rat) := .thenDo (.thenDo .start (.define Rat.num)) .swap
def result := decorate.solve (FirstOrder.run sample)
example : Verified (decorate.design (FirstOrder.reference sample)) result :=
  (FirstOrder.composable.2 sample _ decorate).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 4)
#guard result.answers.min.value == some (0,0)
#guard result.answers.max.value == some (9,9)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end FirstOrderTests

namespace SolidTests
open Problema Problema.Standard

def cube (a b : Rat) : Solid.Expr := .box ⟨⟨a,b⟩,⟨a,b⟩,⟨a,b⟩⟩
def shell (n : Rat) : Solid.Expr := .combine .difference (cube 0 n) (cube 1 (n-1))
def sample : Solids.Input :=
  let s := some (shell 4)
  ⟨[.volume s,.surface s,.contains s (some (1,1,1)),.contains s (some (3,1,1)),
    .volume none,.contains s none],some 100⟩
def decorate : Steps Rat (Rat × Rat) :=
  .thenDo (.thenDo .start (.define fun x => 100 - x)) .swap
def result := decorate.solve (Solids.run sample)
example : Verified (decorate.design (Solids.reference sample)) result :=
  (Solids.composable.2 sample _ decorate).1

#guard Solid.reading sample.queries == [some 56,some 120,some 0,some 1,none,none]
#guard Solid.solve sample.queries == Solid.reading sample.queries
#guard result.answers.one.value == some (44,56)
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 4)
#guard result.answers.min.value == some (100,0)
#guard result.answers.max.value == some (-20,120)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)
#guard (shell 2).surface == 24
#guard (shell (10^30)).volume == 6*(10^30)^2 - 12*10^30 + 8
#guard (Solid.Expr.combine .intersection (cube 1 4) (cube 4 5)).surface == 0
#guard (Solid.Expr.combine .union (cube 1 2) (cube 2 3)).surface == 12
#guard (Solid.Expr.combine .difference (cube 0 1) (cube 0 1)).volume == 0
#guard (cube 1 0).surface == 0

end SolidTests

namespace RegionTests
open Problema Problema.Standard

def sample : Regions.Input :=
  ⟨[some (-1),some 1,some 0],[some 1,some 3,some 2],some 0,some 1,
    [.population,.extremum false [true,false,true],.extremum true [true,false,true],
     .position [some (-1),some 2,some 0],.unrank (some 2) 1,.unrank (some 4) 0],some 4⟩

#guard IntegerRegion.reading sample.lower sample.upper sample.lo sample.hi sample.queries ==
  [some 4,some (-1),some 0,some 2,some 2,none]
#guard IntegerRegion.solve sample.lower sample.upper sample.lo sample.hi sample.queries ==
  [some 4,some (-1),some 0,some 2,some 2,none]
#guard IntegerRegion.unrank [(-1,1),(1,3),(0,2)] 0 1 2 == some [-1,2,0]
#guard IntegerRegion.rank [(-1,1),(1,3),(0,2)] 0 1 [-1,2,0] == some 2
#guard IntegerRegion.solve [some 1,some 0] [some 0,some 0] (some 0) (some 2)
  [.population,.extremum true [true,true]] == [some 0,none]
#guard IntegerRegion.count [(0,10^30),(0,10^30)] 0 (10^30) == (10^30+1)*(10^30+2)/2

def decorate : Steps Rat (Int × Rat) := .thenDo (.thenDo .start (.define Rat.num)) .swap
def result := decorate.solve (Regions.run sample)
example : Verified (decorate.design (Regions.reference sample)) result :=
  (Regions.composable.2 sample _ decorate).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 4)
#guard result.answers.min.value == some (-1,-1)
#guard result.answers.max.value == some (4,4)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end RegionTests

namespace IntProjectionTests

open Problema Problema.Standard

-- For every z there must be a y in [z+t,z+2]. Remove t = 0 and restrict t ≥ -2.
-- Recover y directly for z = 10³⁰, or prove that no such y exists.
def fiber : IntProjection.Formula :=
  let y : IntProjection.Term := ⟨some 0,0,0⟩
  .conj (.cmp .le ⟨some 1,1,0⟩ y) (.cmp .le y ⟨some 1,0,2⟩)
#guard fiber.findWitness 1 (fun _ => 10^30) == some (10^30+1)
#guard fiber.findWitness 3 (fun _ => 10^30) == none

def shift : IntProjection.Formula := .univ (.ex fiber)
def sample : Projections.Input :=
  let t : IntProjection.Term := ⟨none,1,0⟩
  ⟨some (.conj shift (.conj (.cmp .ne t ⟨none,0,0⟩) (.cmp .ge t ⟨none,0,-2⟩))),
   [.least,.greatest,.above (some 0),.below (some 0),.size],some 4⟩

#guard IntProjection.solve sample.formula sample.queries ==
  [some (-2),some 2,some 1,some (-1),some 4]
#guard IntProjection.solve (some shift) [.least,.greatest,.size,.possible,.necessary] ==
  [none,some 2,none,some 1,some 0]
#guard IntProjection.solve (some shift) [.among [none,some (1/2),some 2,some 3]] ==
  [none,none,some 2,none]
#guard IntProjection.solve none [.necessary,.size] == []

def decorate : Steps Rat (Int × Rat) := .thenDo (.thenDo .start (.define Rat.num)) .swap
def result := decorate.solve (Projections.run sample)
example : Verified (decorate.design (Projections.reference sample)) result :=
  (Projections.composable.2 sample _ decorate).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 5)
#guard result.answers.min.value == some (-2,-2)
#guard result.answers.max.value == some (4,4)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end IntProjectionTests

namespace DivisorTests

open Problema Problema.Standard

def literal (n : Int) : Divisors.Expr := .scalar (some (Rat.ofInt n))
def sample : Divisibility.Input :=
  ⟨[.within .multiple (literal (-6)) 13 [literal (-2),literal 3],
    .value (.binary .exactdiv (.binary .lcm (literal (-8)) (literal 6))
      (.binary .gcd (literal 6) (literal (-8)))),
    .value (.binary .exactdiv (literal 0) (literal 0)),
    .value (.binary .coprime (.scalar (some (1/2))) (literal 1))],some 6⟩
#guard Divisors.solve sample.queries == [some (-6),some 0,some 6,some 12,none,none]
#guard Divisors.solve [.within .divisor (literal (-1)) 3 [literal 0],
  .within .multiple (literal (-1)) 3 [literal 0],
  .within .divisor (literal 3) 2 [], .within .multiple (literal 7) 0 [],
  .value (.binary .divides (literal 0) (literal 0)),
  .value (.binary .coprime (literal (-1)) (literal 0))] ==
  [some (-1),some 0,some 1,some 0,some 3,some 4,some 1,some 1]

def decorate : Steps Rat (Rat × Rat) := .thenDo (.thenDo .start (.define fun x => x*x)) .swap
def result := decorate.solve (Divisibility.run sample)
example : Verified (decorate.design (Divisibility.reference sample)) result :=
  (Divisibility.composable.2 sample _ decorate).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 4)
#guard result.answers.min.value == some (36,-6)
#guard result.answers.max.value == some (144,12)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end DivisorTests

namespace NonlinearChecks
open Problema Problema.Standard

def sample : NonlinearSystems.Input :=
  ⟨[some 1,some 0,some 25],[[some 1,some 0,some 1,some 0,some 0,some 13]],
    [.project (some 1) (some 0) (some 0)],some 2⟩
example : Nonlinear.reading sample.level sample.rows sample.queries =
    [some (-3),some (-2),some 2,some 3] := by
  rw [Nonlinear.exact]
  decide +kernel

-- For these four solutions uv = 6. Restore v and exchange the two coordinates.
def exchange : Steps Rat (Rat × Rat) :=
  .thenDo (.thenDo .start (.define (fun u => 6/u))) .swap
def result := exchange.solve (NonlinearSystems.run sample)
example : Verified (exchange.design (NonlinearSystems.reference sample)) result :=
  (NonlinearSystems.composable.2 sample _ exchange).1

#guard result.answers.one.value == some (-2,-3)
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 4)
#guard result.answers.min.value == some (-2,-3)
#guard result.answers.max.value == some (2,3)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

def product : Nonlinear.Column := [some 0,some 1,some 0,some 0,some 0,some 0]
#guard Nonlinear.solve [some 0,some (-1),some 0] [product]
  [.pairs,.infinite,.contains (some 1000000000000) (some 0),.contains (some 0) (some 1),
    .contains (some 2) (some 1)] == [none,some 1,some 1,some 1,some 0]
#guard Nonlinear.solve [some 1,some 0,some (-1)] [product]
  [.pairs,.infinite] == [some 0,some 0]
#guard Nonlinear.solve [some 1,some 0] [product]
  [.pairs,.infinite,.contains (some 0) (some 0)] == [some 1,some 0,some 1]
#guard Nonlinear.solve [some (1/2),some 1] [product] [.infinite] == []
#guard Nonlinear.solve [some 1,some 0] [[none]] [.pairs] == []

end NonlinearChecks

namespace RationalEquationChecks
open Problema Problema.Standard

-- (4x²−1)/(x−1) = 0/(x+1) has two rational solutions and no integer solution.
def halves : Equation.Equality (Option Rat) :=
  ⟨[some (-1),some 0,some 4],[some (-1),some 1],[],[some 1,some 1]⟩
def sample : Equations.Input := ⟨[(.rational,halves),(.integral,halves)],some (1/2)⟩
def decorate : Steps Rat (Rat × Rat) :=
  .thenDo (.thenDo .start (.define (fun x => 1/(x-1)))) .swap
def result := decorate.solve (Equations.run sample)
example : Verified (decorate.design (Equations.reference sample)) result :=
  (Equations.composable.2 sample _ decorate).1

#guard Equation.solve sample.queries == [some (1/2),some (-1/2)]
#guard Equation.solve [(.integral,halves)] == []
#guard result.answers.one.value == some (-2,1/2)
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 2)
#guard result.answers.min.value == some (-2/3,-1/2)
#guard result.answers.max.value == some (-2,1/2)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

def hole : Equation.Equality (Option Rat) :=
  ⟨[some (-1),some 0,some 1],[some (-1),some 1],[some 1,some 1],[some 1]⟩
#guard Equation.solve [(.rational,hole),(.infinite,hole),(.infinite,{hole with b := []}),
  (.infinite,{hole with d := [none]})] == [some 1,some 0]
#guard Equation.solve [(.rational,{hole with c := [some 2]})] == []
#guard Equation.solve [(.rational,{hole with c := [some 0]})] == [some (-1)]

end RationalEquationChecks

namespace PolySystemTests

open Problema Problema.Standard

-- x³ = x, y² = xy, z = xy, z = 1. Only the two equal nonzero sign pairs survive.
def coupled : PolySystem.System :=
  ⟨[[[],[(-1,[])],[]], [[],[(-1,[1])]], [[(-1,[1,1])]]],
    [[(1,[0,0,1]),(-1,[])]], [(1,[1,0,0]),(2,[0,1,0])]⟩
def sample : PolySystems.Input := ⟨some coupled, some 3⟩
def decorate : Steps Rat (Rat × Rat) := .thenDo (.thenDo .start (.define fun y => y/3)) .swap
def result := decorate.solve (PolySystems.run sample)
example : Verified (decorate.design (PolySystems.reference sample)) result :=
  (PolySystems.composable.2 sample _ decorate).1

#guard PolySystem.solve (some coupled) == [some 3, some (-3)]
#guard PolySystem.reading (some coupled) == PolySystem.solve (some coupled)
#guard PolySystem.solve (some ⟨[],[],[(2,[])]⟩) == [some 2]
#guard PolySystem.solve (some ⟨[[[(-2,[])],[]]],[],[(1,[1])]⟩) == []
#guard PolySystem.solve none == []
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 2)
#guard result.answers.min.value == some (-1,-3)
#guard result.answers.max.value == some (1,3)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end PolySystemTests

namespace PlaneTests
open Problema Problema.Standard

def p (x y : Rat) := Plane.Construction.given (some x) (some y)
def t : Plane.Figure := ⟨p 0 0,p 1 0,p 0 1⟩
def opposite := Plane.Construction.transfer true t.a t.b t.c (p 1 3) (p 5 3)
def center := Plane.Construction.circumcenter (p 1 3) (p 5 3) opposite
def image : Plane.Figure := ⟨p 1 3,p 5 3,opposite⟩
def sample : Planes.Input :=
  ⟨[.abscissa center,.ordinate center,.congruent t image,.similar t image,
    .scalesquared t image,.distancesquared center opposite],some 10⟩
#guard Plane.solve sample.queries == [some 3,some 1,some 0,some 1,some 16,some 8]
def singleton : Plane.Figure := ⟨p 2 3,p 2 3,p 2 3⟩
#guard Plane.solve [.congruent singleton singleton,.similar singleton singleton,
    .scalesquared singleton singleton,.similar t singleton,.scalesquared t singleton,
    .ordinate (.reflect t.c t.a t.a),.abscissa (.circumcenter t.a t.b (p 2 0)),
    .ordinate (.given none (some 1))] == [some 1,some 1,none,some 0,none,none,none,none]
#guard Plane.solve [.similar ⟨t.a,t.a,t.b⟩ ⟨t.c,t.c,t.a⟩,
    .scalesquared ⟨t.a,t.a,t.b⟩ ⟨t.c,t.c,t.a⟩,
    .distancesquared (.reflect (.reflect t.c t.a t.b) t.a t.b) t.c] == [some 1,some 1,some 0]

def decorate : Steps Rat (Rat × Rat) := .thenDo (.thenDo .start (.define fun x => 10-x)) .swap
def result := decorate.solve (Planes.run sample)
example : Verified (decorate.design (Planes.reference sample)) result :=
  (Planes.composable.2 sample _ decorate).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 5)
#guard result.answers.min.value == some (10,0)
#guard result.answers.max.value == some (-6,16)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end PlaneTests

namespace RadicalTests

open Problema Problema.Standard

def u := Radical.Expr.surd (some 1) (some 1)
def v := Radical.Expr.conjugate u
def sample : Radicals.Input :=
  ⟨some 2, [.value u, .value (.mul u v), .trace u, .norm u, .sign v,
     .compare u v, .coefficient (.power u 3), .constant (.power v 3)], some 7⟩
def decorate : Steps Rat (Int × Rat) := .thenDo (.thenDo .start (.define Rat.num)) .swap
def result := decorate.solve (Radicals.run sample)
example : Verified (decorate.design (Radicals.reference sample)) result :=
  (Radicals.composable.2 sample _ decorate).1

#guard Radical.solve sample.radicand sample.queries ==
  [none,some (-1),some 2,some (-1),some (-1),some 1,some 5,some 7]
#guard Radical.solve (some (4/9)) [.value v,.compare u (.surd (some (5/3)) (some 0))] ==
  [some (1/3),some 0]
#guard Radical.solve (some 0) [.value v,.coefficient v,.sign (.sub u v)] ==
  [some 1,some (-1),some 0]
#guard Radical.solve (some (-1)) [.value u] == []
#guard Radical.solve none [.norm v] == []
#guard Radical.solve (some 2) [.value (.power (.surd none (some 0)) 0)] == [none]
#guard Radical.solve (some 2) [.sign (.power v 63),.sign (.power v 64)] ==
  [some (-1),some 1]
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 5)
#guard result.answers.min.value == some (-1,-1)
#guard result.answers.max.value == some (7,7)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end RadicalTests

namespace SignChartTests
open Problema Problema.Standard

-- At 2 a common factor leaves a hole. At 5 the inequality includes equality.
def sample : SignCharts.Input :=
  ⟨some (.ratio .le 1 [(2,2),(5,1)] [(2,2)]),
    [(.edge false false,some (.cut .ge 2)),(.edge false true,some (.cut .ge 2)),
     (.edge true true,some .line),(.edge false false,some .line),
     (.every,some (.cut .le 5)),(.possible,some (.cut .gt 2)),(.possible,none)],some 4⟩
#guard SignChart.solve sample.predicate sample.queries ==
  [some 2,none,some 5,none,some 0,some 1,none]
#guard SignChart.solve (some (.ratio .gt (-1) [(0,10^30+1)] []))
  [(.edge true false,some .line),(.edge true true,some .line)] == [some 0,none]
#guard SignChart.solve (some (.ratio .lt 0 [] []))
  [(.possible,some .line),(.every,some (.complement .line))] == [some 0,some 1]

def decorate : Steps Rat (Int × Rat) := .thenDo (.thenDo .start (.define Rat.num)) .swap
def result := decorate.solve (SignCharts.run sample)
example : Verified (decorate.design (SignCharts.reference sample)) result :=
  (SignCharts.composable.2 sample _ decorate).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 4)
#guard result.answers.min.value == some (0,0)
#guard result.answers.max.value == some (5,5)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end SignChartTests

namespace PiecewiseTests

open Problema Problema.Standard

-- At level two, |x| + |x-2| - 4 max(x-3,0) has the interval [0,2] and point 4.
def bends : List (Option Piecewise.Knot) :=
  [some (.absolute 1 2), some (.absolute 1 0), some ⟨3,0,-4⟩]
def sample : PiecewiseFunctions.Input :=
  ⟨some 0, some 0, bends, [(.points,some 2),(.starts,some 2),(.ends,some 2)], some 4⟩

#guard Piecewise.solve (some 0) (some 0) bends [(.roots,some 2)] == []
#guard Piecewise.solve (some 0) (some 0) bends [(.points,some 2)] == [some 0,some 2,some 4]
#guard Piecewise.solve (some 0) (some 0) bends [(.flat,some 2),(.lefttail,some 2),
  (.righttail,some 2)] == [some 1,some 0,some 0]
#guard Piecewise.solve (some 1) (some 0) [some (.absolute 1 0)] [(.lefttail,some 0),
  (.righttail,some 0),(.points,some 0)] == [some 1,some 0,some 0]
#guard Piecewise.solve (some 0) (some 0) [] [(.lefttail,some 0),
  (.righttail,some 0),(.roots,some 0)] == [some 1,some 1]
#guard Piecewise.solve (some 0) (some 0) [none] [(.flat,some 0)] == []

def decorate : Steps Rat (Rat × Rat) := .thenDo (.thenDo .start (.define fun x => x*x)) .swap
def result := decorate.solve (PiecewiseFunctions.run sample)
example : Verified (decorate.design (PiecewiseFunctions.reference sample)) result :=
  (PiecewiseFunctions.composable.2 sample _ decorate).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 3)
#guard result.answers.min.value == some (0,0)
#guard result.answers.max.value == some (16,4)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end PiecewiseTests

namespace TriangleTests
open Problema Problema.Standard

def sample : Triangles.Input :=
  ⟨some ⟨(0,0),(3,0),(0,4)⟩,
    [⟨0,.side⟩,⟨0,.altitude⟩,⟨0,.circumradius⟩,⟨0,.tangent⟩,
     ⟨1,.sine⟩,⟨2,.cosine⟩,⟨1,.spread⟩,⟨2,.cosinesquared⟩],some 4⟩
#guard Triangle.solve sample.figure sample.queries ==
    [some 5,some (12/5),some (5/2),none,some (4/5),some (4/5),some (16/25),some (16/25)]
#guard Triangle.solve (some ⟨(0,0),(1,1),(-1,7)⟩)
    [⟨1,.side⟩,⟨2,.side⟩,⟨0,.sine⟩,⟨0,.cosine⟩] == [none,none,some (4/5),some (3/5)]
#guard Triangle.solve (some ⟨(0,0),(1,0),(1,0)⟩)
    [⟨0,.altitude⟩,⟨0,.cotangent⟩,⟨0,.tangent⟩,⟨0,.cosine⟩,⟨0,.circumradiussquared⟩,
     ⟨1,.sine⟩] == [none,none,some 0,some 1,none,none]
#guard Triangle.solve none [⟨0,.signedarea⟩] == [none]

def decorate : Steps Rat (Rat × Rat) := .thenDo (.thenDo .start (.define fun x => x*x)) .swap
def result := decorate.solve (Triangles.run sample)
example : Verified (decorate.design (Triangles.reference sample)) result :=
  (Triangles.composable.2 sample _ decorate).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 5)
#guard result.answers.min.value == some (256/625,16/25)
#guard result.answers.max.value == some (25,5)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end TriangleTests

namespace TrigIdentityChecks
open Problema Problema.Standard

def s : TrigIdentity.Expr 1 := .sin ⟨[1], by decide⟩
def c : TrigIdentity.Expr 1 := .cos ⟨[1], by decide⟩
def input : TrigIdentities.Input :=
  ⟨1, some (s.pow 2),
    [.identity (some ((TrigIdentity.Expr.const 1).sub (c.pow 2))),
     .offset (some ((c.pow 2).neg.add (.const (3/2)))),
     .offset (some c), .identity (some s), .evaluate [[some 0,some 0]]], some 1⟩
def attach : Steps Rat (Int × Rat) := .thenDo (.thenDo .start (.define Rat.num)) .swap
def result := attach.solve (TrigIdentities.run input)
example : Verified (attach.design (TrigIdentities.reference input)) result :=
  (TrigIdentities.composable.2 input _ attach).1
#guard TrigIdentity.solve 1 (some (s.pow 2)) input.queries ==
  [some 1,some (-1/2),none,some 0,none]
#guard result.answers.one.value == some (1,1)
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 3)
#guard result.answers.min.value == some (-1,-1/2)
#guard result.answers.max.value == some (1,1)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)
#guard (TrigIdentities.run {input with source := none}).answers.one.value.isNone

-- The typed theorem needs no bound on frequencies.
def high : TrigIdentity.Expr 1 := .sin ⟨[10^80], by decide⟩
#guard high.agrees (.neg (.sin ⟨[-(10^80)], by decide⟩))
example : ∃ x, s.eval x ≠ c.eval x :=
  (s.counterexample c).mp (by decide +kernel)

end TrigIdentityChecks

namespace RotationTests

open Problema Problema.Standard

def first : Rotation.Equation := ⟨⟨.sin,2,0⟩,⟨.sin,1,0⟩⟩
def second : Rotation.Equation := ⟨⟨.cos,1,0⟩,⟨.cos,0,1/6⟩⟩
def sample : Rotations.Input :=
  ⟨Rotation.problem true false (some 0) (some 1) (some first) [some second],some (5/6)⟩

#guard Rotation.solve sample.system == [some (1/6),some (5/6)]
#guard Rotation.solve (Rotation.problem true false (some 0) (some 1) (some first) []) ==
  [some 0,some (1/6),some (1/2),some (5/6)]
#guard Rotation.solve (Rotation.problem true true (some 0) (some 0) (some first) []) == [some 0]
#guard Rotation.solve (Rotation.problem false true (some 0) (some 0) (some first) []) == []
#guard Rotation.solve (Rotation.problem true true (some 0) (some 1) (some first) [none]) == []

def decorate : Steps Rat (Int × Rat) := .thenDo (.thenDo .start (.define Rat.num)) .swap
def result := decorate.solve (Rotations.run sample)
example : Verified (decorate.design (Rotations.reference sample)) result :=
  (Rotations.composable.2 sample _ decorate).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 2)
#guard result.answers.min.value == some (1,1/6)
#guard result.answers.max.value == some (5,5/6)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end RotationTests

namespace FunctionLimitTests

open Problema Problema.Standard

-- At 1/2 the left branch has a removable singularity and the two limits differ.
def hole : FunctionLimit.Branch :=
  ⟨[some 1,some (-3),some 0,some 4],[some 3,some (-12),some 12]⟩
def line : FunctionLimit.Branch := ⟨[some (-3),some 1],[some 1]⟩
def pole : FunctionLimit.Branch := ⟨[some 1],[some (-1),some 2]⟩
def sample : FunctionLimits.Input :=
  let a := some (1/2 : Rat)
  ⟨[⟨.left,a,.split hole line⟩,⟨.right,a,.split hole line⟩,
    ⟨.both,a,.split hole line⟩,⟨.both,a,.split hole ⟨[some 0,some 1],[some 1]⟩⟩,
    ⟨.left,a,.single pole⟩,⟨.both,a,.single ⟨[],pole.denominator⟩⟩,
    ⟨.right,a,.single ⟨[some 1],[]⟩⟩,⟨.left,none,.single line⟩],some 0⟩

#guard FunctionLimit.solve sample.queries ==
  [some (1/2),some (-5/2),none,some (1/2),none,some 0,none,none]
def swap : Steps Rat (Rat × Rat) := .thenDo (.thenDo .start (.define fun x => -x)) .swap
def result := swap.solve (FunctionLimits.run sample)
example : Verified (swap.design (FunctionLimits.reference sample)) result :=
  (FunctionLimits.composable.2 sample _ swap).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 3)
#guard result.answers.min.value == some (5/2,-5/2)
#guard result.answers.max.value == some (-1/2,1/2)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end FunctionLimitTests

namespace DerivativeTests
open Problema Problema.Standard

-- (2t − 1)⁴ has a strict minimum despite the vanishing second derivative.
def sample : Derivatives.Input :=
  ⟨[some 1,some (-8),some 24,some (-32),some 16],
    [.extrema true false,.extrema false false,.extrema true true,
     .differentiate 2 (some (1/2)),.differentiate 4 (some 0),.tangent (some 0) (some 1)],
    some 384⟩

#guard Derivative.solve sample.coefficients sample.queries ==
  [some (1/2),some 0,some 0,some 384,some (-7)]
#guard Derivative.solve [some 0,some 0,some 0,some 1]
  [.stationary,.extrema true false,.extrema false false] == [some 0]
#guard Derivative.solve [some 2,some 0] [.stationary,.differentiate 8 (some 0)] == [some 0]
#guard Derivative.solve [none] [.differentiate 1 (some 0)] == []
#guard Derivative.solve [] [.differentiate 0 none,.tangent (some 0) none] == [none,none]

def decorate : Steps Rat (Int × Rat) := .thenDo (.thenDo .start (.define Rat.num)) .swap
def result := decorate.solve (Derivatives.run sample)
example : Verified (decorate.design (Derivatives.reference sample)) result :=
  (Derivatives.composable.2 sample _ decorate).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 4)
#guard result.answers.min.value == some (-7,-7)
#guard result.answers.max.value == some (384,384)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end DerivativeTests

namespace IntegralTest
open Problema Problema.Standard

def sample : Integrals.Input :=
  let p := [some 0,some 0,some 1]
  let area := fun a b => Integral.Query.interval (some a) (some b) p
  ⟨[area 1 0, .anchored (some 0) (some 1) p, .add (area 0 1) (area 1 0),
    .sub (area 0 2) (area 1 2), .interval (some 1) (some 1) [none]], some 0⟩
def attach : Steps Rat (Nat × Rat) :=
  .thenDo (.thenDo .start (.define Rat.den)) .swap
def result := attach.solve (Integrals.run sample)
example : Verified (attach.design (Integrals.reference sample)) result :=
  (Integrals.composable.2 sample _ attach).1
example : Integral.reading sample.queries = Integral.solve sample.queries :=
  Integral.exact _
#guard Integral.solve sample.queries == [some (-1/3),some (1/3),some 0,some (1/3),none]
#guard result.answers.one.value == some (3,-1/3)
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 3)
#guard result.answers.min.value == some (3,-1/3)
#guard result.answers.max.value == some (3,1/3)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)
#guard Integral.evaluate (List.replicate 63 0 ++ [64]) (-1) 2 == (2 : Rat)^64 - 1

end IntegralTest

namespace ConvergenceTests

open Problema Problema.Standard

-- Equal growing modes cancel before a geometric series and a telescope are summed.
def sample : ConvergentSeries.Input :=
  ⟨[Convergence.query .series false [some ⟨2,3⟩,some ⟨3,-1/2⟩,some ⟨-2,3⟩]
      [Convergence.reciprocalTail (some (-1)) (some (2/3)) 2],
    Convergence.query .series false [some ⟨1,1⟩] [],
    Convergence.query .series true [some ⟨1,1⟩] [],
    Convergence.query .limit false [some ⟨2,1⟩] [],
    Convergence.query .limit true [some ⟨1,-1⟩] [],
    Convergence.query .limit true [] [Convergence.reciprocalTail (some 1) (some 0) 1]],
    some 1⟩
#guard Convergence.solve sample.queries == [some (-1/4),none,some 0,some 2,some 0,none]
#guard Convergence.solve [
  Convergence.query .limit false [some ⟨1,-2⟩,some ⟨1,2⟩] [],
  Convergence.query .series false [some ⟨1,1-1/(10 : Rat)^30⟩] [],
  Convergence.query .series true [some ⟨0,3⟩] [],
  Convergence.query .limit true [none] []] == [none,some ((10 : Rat)^30),some 1,none]

def square : Steps Rat (Rat × Rat) := .thenDo (.thenDo .start (.define fun x => x*x)) .swap
def result := square.solve (ConvergentSeries.run sample)
example : Verified (square.design (ConvergentSeries.reference sample)) result :=
  (ConvergentSeries.composable.2 sample _ square).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 3)
#guard result.answers.min.value == some (1/16,-1/4)
#guard result.answers.max.value == some (4,2)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end ConvergenceTests

namespace FiniteGroupTests

open Problema Problema.Standard

def parity : Fin 4 → Fin 2 := [0,1,0,1].get
def sample : Groups.Input :=
  ⟨4,(· + ·),[.morphism .kernel 2 (· + ·) (some parity),
    .morphism .image 2 (· + ·) (some parity), .generatedsize (some [1]),
    .subgroup (some [0,2]), .subgroup (some [2]), .subgroup none], some 4⟩
#guard Group.solve sample.n sample.table sample.queries ==
  [some 0,some 2,some 0,some 1,some 4,some 1,some 0,none]
#guard Group.solve 2 (fun x y => x+y+1) [.unit,.generated (some [])] == [some 1,some 1]
#guard Group.solve 2 (fun _ y => y) [.isgroup,.unit,.center] == [some 0]
#guard Group.solve 0 Fin.elim0 [.isgroup,.abelian] == [some 0]
#guard Group.solve 3 (· + ·) [.generated (Group.elements [some (Rat.mk' 1 2)])] == []
#guard Group.solve 4 (· + ·) [.morphism .kernel 2 (· + ·) (some [0,0,0,1].get)] == []

def pair : Steps Rat (Int × Rat) := .thenDo (.thenDo .start (.define Rat.num)) .swap
def result := pair.solve (Groups.run sample)
example : Verified (pair.design (Groups.reference sample)) result :=
  (Groups.composable.2 sample _ pair).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 4)
#guard result.answers.min.value == some (0,0)
#guard result.answers.max.value == some (4,4)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end FiniteGroupTests

namespace RingTests
open Problema Problema.Standard

-- The two-class quotient has a single unit. The coset of 3 contains 1 and 3.
def four : Ring.Ops (Fin 4) := ⟨0,1,(· + ·),(· * ·)⟩
def evens (x : Fin 4) := decide (x.val % 2 = 0)
def input : Rings.Input := ⟨4,four,evens,[.order,.units,.coset (some 3)],some 2⟩

#guard Ring.solve 4 four evens input.queries == [some 2,some 1,some 1,some 3]
#guard Ring.solve 4 four evens [.roots (.plus .indeterminate (.label (some 2)))
    (.times .indeterminate .indeterminate)] == [some 0,some 1]
#guard Ring.solve 4 four evens [.roots (.label none) (.label none),.coset (some (1/2))] == []
#guard Ring.solve 4 four (fun _ => true) [.order,.units] == [some 1,some 0]
#guard Ring.solve 4 four (fun x => decide (x < 2)) [.isRing,.ideal,.order] == [some 1,some 0]
#guard Ring.solve 4 {four with one := 2} evens [.isRing,.ideal,.order] == [some 0,some 0]

def decorate : Steps Rat (Rat × Rat) := .thenDo (.thenDo .start (.define fun x => x-1)) .swap
def result := decorate.solve (Rings.run input)
example : Verified (decorate.design (Rings.reference input)) result :=
  (Rings.composable.2 input _ decorate).1

#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 3)
#guard result.answers.min.value == some (0,1)
#guard result.answers.max.value == some (2,3)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end RingTests

namespace FieldTests
open Problema Problema.Standard

def two : Field.Table 2 :=
  ⟨0,1,List.get [List.get [0,1],List.get [1,0]],
    List.get [List.get [0,0],List.get [0,1]]⟩
def four : Field.Table 4 :=
  ⟨0,1,List.get [List.get [0,1,2,3],List.get [1,0,3,2],List.get [2,3,0,1],List.get [3,2,1,0]],
    List.get [List.get [0,0,0,0],List.get [0,1,2,3],List.get [0,2,3,1],List.get [0,3,1,2]]⟩

-- The prime field embeds into the quadratic extension. Conjugation
-- swaps labels 2 and 3. Sending 1 to 2 invalidates a proposed lift.
def sample : Fields.Input :=
  let a := Field.Expr.label (n := 4) (some 2)
  let b := Field.Expr.lift 2 two (List.get [0,1]) (.label (some 1)) (n := 4)
  ⟨4,four,[.field,.embedding 2 two (List.get [0,1]),.embedding 2 two (List.get [0,2]),
    .subfield (fun i => decide (i.val < 2)),.subfield (fun i => decide (i.val < 3)),
    .value (.apply .add a b),.value (.lift 4 four (List.get [0,1,3,2]) a),
    .value (.apply .div b a),.value (.lift 2 two (List.get [0,2]) (.label (some 1)))],some 2⟩
#guard Field.solve 4 four sample.queries ==
  [some 1,some 1,some 0,some 1,some 0,some 3,some 3,some 3,none]
#guard Field.solve 2 {two with mul := two.add} [.field,.value (.label (some 1))] == [some 0,none]
#guard Field.solve 2 two [.value (.label (some (1/2))),.value (.label (some 2)),
  .value (.apply .div (.label (some 0)) (.label (some 0)))] == [none,none,none]

def decorate : Steps Rat (Int × Rat) := .thenDo (.thenDo .start (.define Rat.num)) .swap
def result := decorate.solve (Fields.run sample)
example : Verified (decorate.design (Fields.reference sample)) result :=
  (Fields.composable.2 sample _ decorate).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 3)
#guard result.answers.min.value == some (0,0)
#guard result.answers.max.value == some (3,3)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end FieldTests

namespace ODETests

open Problema Problema.Standard

-- y‴ = 6 with y(−1) = −1, y(1) = 1 and y″(1/2) = 3 gives y(t) = t³.
def sample : ODEs.Input :=
  ⟨[some 6], [ODE.ends (some (-1)) (some (-1)) (some 1) (some 1), ODE.pin (some (1/2)) (some 3)],
   [.jet 0 (some 2), .jet 1 (some 2), .integral (some 2) (some 0), .jet 3 none], some 10⟩
#guard ODE.solve sample.forcing sample.conditions sample.queries == [some 8,some 12,some (-4),none]
#guard ODE.solve [] [ODE.pin (some 1) (some 2)] [.jet 0 (some 9),.jet 1 (some 9)] ==
  [some 2,some 0]
#guard ODE.solve [none] sample.conditions sample.queries == []
#guard ODE.solve [] [ODE.ends (some 1) (some 0) (some 1) (some 0)] sample.queries == []

def decorate : Steps Rat (Rat × Rat) := .thenDo (.thenDo .start (.define fun x => x+1)) .swap
def result := decorate.solve (ODEs.run sample)
example : Verified (decorate.design (ODEs.reference sample)) result :=
  (ODEs.composable.2 sample _ decorate).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 3)
#guard result.answers.min.value == some (-3,-4)
#guard result.answers.max.value == some (13,12)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end ODETests

namespace PDETests
open Problema Problema.Standard

-- u(x,t) = (x − t + 1/2)² + t² − 1/4. The trace time is 1/2.
def sample : PDEs.Input :=
  ⟨[some 1], [some 0,some 2], some (1/2), [some 0,some 0,some 1],
   [(.value,some 1,some 0),(.partialx,some 1,some 0),(.partialt,some 1,some 0),
    (.value,some 1,some (1/2)),(.partialx,none,some 0)], some 3⟩

#guard PDE.solve sample.speed sample.source sample.start sample.profile sample.queries ==
  [some 2,some 3,some (-3),some 1,none]
#guard PDE.solve [none] [] (some 0) [] sample.queries == []
#guard PDE.solve [] [none] (some 0) [] sample.queries == []
#guard PDE.solve [] [] none [] sample.queries == []
#guard PDE.solve [] [] (some 0) [none] sample.queries == []
#guard PDE.solve [] [] (some 0) [] sample.queries == [some 0,some 0,some 0,some 0,none]

def signed : Steps Rat (Rat × Rat) := .thenDo (.thenDo .start (.define Neg.neg)) .swap
def result := signed.solve (PDEs.run sample)
example : Verified (signed.design (PDEs.reference sample)) result :=
  (PDEs.composable.2 sample _ signed).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 4)
#guard result.answers.min.value == some (3,-3)
#guard result.answers.max.value == some (-3,3)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end PDETests

namespace ContinuityTests
open Problema Problema.Standard

def hole : FunctionLimit.Branch := ⟨[some (-1),some 0,some 1],[some (-1),some 1]⟩
def line : FunctionLimit.Branch := ⟨[some 3,some (-1)],[some 1]⟩
def sample : Continuity.Input :=
  ⟨[Continuous.join (some 1) (.split hole line) none,
    Continuous.join (some 1) (.single hole) (some (some 2)),
    Continuous.join (some 1) (.single hole) (some (some 0)),
    some (.sequence true (-1) 1 [1,0,-1] [0,3] (some (1/2))),
    some (.sequence true 0 1 [1] [0,3] (some (1/2))),
    some (.sequence false 0 1 [1] [0,3] (some 1)),
    some (.sequence false (-1) 0 [1] [] none),
    some (.sequence true 1 1 [1] [] none),
    some (.sequence true 2 2 [-2,1] [] none),
    some (.sequence true 2 3 [-2,1] [] none),
    Continuous.sequence true (some 0) (some 1) [some 1] [] (some none)],some 3⟩

#guard Continuous.solve sample.queries ==
  [some 2,some 1,some 0,some (3/2),none,some 4,some 0,some 1,some 1,some 0,none]
def swap : Steps Rat (Rat × Rat) := .thenDo (.thenDo .start (.define fun x => -x)) .swap
def result := swap.solve (Continuity.run sample)
example : Verified (swap.design (Continuity.reference sample)) result :=
  (Continuity.composable.2 sample _ swap).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 5)
#guard result.answers.min.value == some (0,0)
#guard result.answers.max.value == some (-4,4)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end ContinuityTests

namespace CompactnessTests

open Problema Problema.Standard

-- Two tails with their common limit. The open balls miss the endpoints ±2.
def balls : List Compact.Ball := [⟨6,1⟩,⟨-6,1⟩,⟨3,1⟩,⟨-3,1⟩,⟨0,2⟩]
def sample : Compactness.Input :=
  ⟨[some ⟨0,6⟩,some ⟨0,-6⟩,some ⟨0,0⟩],
    [some .compact,some (.covers balls),some (.gaps balls)],some 1⟩
#guard Compact.solve sample.tails sample.queries ==
  [some 1,some 0,some 2,some (-2),none]
#guard Compact.solve [some ⟨0,3⟩,some ⟨1,-2⟩] [some .compact] == [some 1]
#guard Compact.solve [some ⟨0,3⟩,some ⟨1,-3/2⟩] [some .missing] == [some 0,none]
#guard Compact.solve [some ⟨0,1⟩]
  [some (.gaps [⟨1,1-1/(10 : Rat)^30⟩])] == [some (1/(10 : Rat)^30)]
#guard Compact.solve [none] [some .compact] == []
#guard Compact.solve [] [some .compact,none,some (.covers [])] == [some 1,some 1]

def square : Steps Rat (Rat × Rat) := .thenDo (.thenDo .start (.define fun x => x*x)) .swap
def result := square.solve (Compactness.run sample)
example : Verified (square.design (Compactness.reference sample)) result :=
  (Compactness.composable.2 sample _ square).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 4)
#guard result.answers.min.value == some (4,-2)
#guard result.answers.max.value == some (4,2)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end CompactnessTests

namespace MeasureTests

open Problema Problema.Standard

def generators : Topology.Family 3 := [Topology.points [0,1]]
def split : Topology.Region 3 := Topology.points [1,2]
def sample : Measures.Input :=
  ⟨3,generators,[some 1,some 2,some 1],
    [.event split,.mass split,.atom 1,.inner split,.outer split,
     .measurable [some 1,some 2,some 3],.integrate [some 1,some 2,some 3],
     .measurable [some (-1),some (-1),some 2],.integrate [some (-1),some (-1),some 2]],some 4⟩
def answers : List (Option Rat) := [some 0,none,some 3,some 1,some 4,some 0,none,some 1,some (-1)]
#guard Measure.reading 3 generators sample.weights sample.queries == answers
#guard Measure.solve 3 generators sample.weights sample.queries == answers
#guard Measure.solve 0 [] [] [.integrate [],.measurable []] == [some 0,some 1]
#guard Measure.solve 1 [] [none] [.atom 0] == []
#guard Measure.solve 2 [] [some 0,some 0] [.integrate [some 1],.measurable [some 1,none]] == [none,none]

def decorate : Steps Rat (Int × Rat) := .thenDo (.thenDo .start (.define Rat.num)) .swap
def result := decorate.solve (Measures.run sample)
example : Verified (decorate.design (Measures.reference sample)) result :=
  (Measures.composable.2 sample _ decorate).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 5)
#guard result.answers.min.value == some (-1,-1)
#guard result.answers.max.value == some (4,4)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end MeasureTests

namespace InductiveRuleTests

open Problema Problema.Standard

def cycle : Induction.Rules 5 :=
  [⟨1,[0],true⟩,⟨0,[],true⟩,⟨3,[2],true⟩,⟨2,[3],true⟩,⟨4,[],false⟩]
def sample : InductiveRules.Input :=
  ⟨5,cycle,[.members,.size,.derivable 2,.project [some (-1/2),none],
     .invariant (Induction.atoms [0,1,2]),.closed (Induction.atoms [0,1,2]),
     .fixed (Induction.atoms [0,1,2,3]),.fixed (Induction.atoms [0,1,4]),
     .proof 1 [0,1],.proof 1 [1,0],.proof 1 [0,1,4]],some 2⟩
def answers : List (Option Rat) :=
  [some 0,some 1,some 2,some 0,some (-1/2),none,some 1,some 0,some 1,some 0,some 1,some 0,some 0]
#guard Induction.construct cycle == [0,1]
#guard Induction.solve sample.n sample.rules sample.queries == answers
example : Induction.reading sample.n sample.rules sample.queries = answers := by
  rw [Induction.exact]
  rfl
example : Induction.Generated cycle 1 := (Induction.check_complete cycle 1).mp (by decide)
example : ¬ Induction.Generated cycle 2 := by rw [← Induction.construct_iff]; decide
#guard Induction.solve 0 [] [.members,.size,.fixed Fin.elim0] == [some 0,some 1]

def decorate : Steps Rat (Int × Rat) := .thenDo (.thenDo .start (.define Rat.num)) .swap
def result := decorate.solve (InductiveRules.run sample)
example : Verified (decorate.design (InductiveRules.reference sample)) result :=
  (InductiveRules.composable.2 sample _ decorate).1
#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 4)
#guard result.answers.min.value == some (-1,-1/2)
#guard result.answers.max.value == some (2,2)
#guard result.answers.prove.value.isSome
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end InductiveRuleTests

namespace ConjectureTests
open Problema Problema.Standard

def theory : Conjecture.Theory 6 :=
  [⟨some 1,3,[0,1]⟩,⟨some 1,4,[3]⟩,⟨some 1,4,[2]⟩,⟨none,5,[]⟩]
def sample : Conjectures.Input :=
  ⟨6,theory,[.height [0,1] 4,.refute [0,1] 5,.follows [0] 4],some 2⟩

example : Conjecture.Derivation theory [0,1] 2 4 :=
  (Conjecture.search_exact ..).mp (by decide)
example : ¬Conjecture.Entails theory [0,1] 5 :=
  fun p => by have := (Conjecture.entails_exact ..).mpr p; revert this; decide

#guard Conjecture.solve 6 theory sample.queries == [some 2,some 27,some 0]
#guard Conjecture.solve 6 theory [.explain [0,1,2] 4] == [some 4,some 3]
#guard Conjecture.solve 6 theory [.height [1] 1,.height [1] 4,.refute [2] 4] == [some 0,none,none]
#guard Conjecture.solve 2 [⟨some 1,0,[1]⟩,⟨some 1,1,[0]⟩]
  [.refute [] 1,.theorems [0]] == [some 0,some 0,some 1]

def decorate : Steps Rat (Int × Rat) := .thenDo (.thenDo .start (.define Rat.num)) .swap
def result := decorate.solve (Conjectures.run sample)
example : Verified (decorate.design (Conjectures.reference sample)) result :=
  (Conjectures.composable.2 sample _ decorate).1

#guard result.answers.one.value.isSome
#guard result.answers.unique.value.isNone
#guard result.answers.all.value.isSome
#guard result.answers.count.value == some (some 3)
#guard result.answers.min.value == some (0,0)
#guard result.answers.max.value == some (27,27)
#guard result.answers.prove.value.isNone
#guard (match result.answers.classify.value with | some .boundedMany => true | _ => false)

end ConjectureTests

namespace CompressionChecks
open Problema.Compression

-- Both transitions reach the same state and have the same price.
-- They must still contribute two different words.
def graph : Machine := [(true,[(0,7),(0,7)])]
def good : Layer := ⟨[(1,7)],[[],[(1,0),(1,0)]]⟩
example : check graph [good] := by decide
example : result graph [good] 0 = (2,7,7) := by decide
example : ¬ check graph [⟨[(1,7)],[[],[(1,0)]]⟩] := by decide
example : ¬ check graph [⟨[(1,6)],good.rows⟩] := by decide
example : ordinal graph 0 [0] = 0 ∧ ordinal graph 0 [1] = 1 := by decide

-- A common offset can hide a permutation. A single altered cost breaks it.
def reordered : Machine := [(true,[(0,2),(1,3)]),(true,[(1,5),(0,4)])]
def shifted : Layer := ⟨[(1,2),(1,4)],[[],[(1,0),(1,1)]]⟩
example : check reordered [shifted] := by decide
example : ¬ check reordered [⟨[(1,2),(1,3)],shifted.rows⟩] := by decide

open Problema.Prefix Problema.Profile Problema.Packed

-- The two children of 27 refine opposite parities. The radix is larger
-- than the maximum number of leaves even if no branch is removed.
example : (representatives [27] 10 5).length = count 64 10 5 (bins 10 [27]) := by
  rw [sum_count]
  exact correct rfl (by decide) _ _ (by decide)

-- Arithmetic from the 23-step study. The independent census additionally
-- checks the origin of these frequencies and the small initial cases.
set_option exponentiation.threshold 2048 in
set_option maxRecDepth 8192 in
example : count (2^1025) 23 1001 [21764,33703,24775,12169,4273,1083,189,21,1] =
    14895293972625419506170655133248403237282757627529045341270172042986747414889963184211474825014128992625897434299120359013035182879464598362675800390932372185164308975973930928952135987434008002195678062361008974128488572967972654369715498529311575872778532621792110114139820714126396336535 := by decide +kernel
end CompressionChecks

namespace OrbitChecks
open Problema.Delayed Problema.Prefix Problema.Links

-- No depth bound. The starts can exceed any user-supplied threshold
-- while still belonging to the compressed survivor classes.
example (delay lower : Nat) :
    ∃ n ≥ lower, Delays 27 23 19683 27 delay n ∧
      Pending (2^(23+delay)) (representatives [27] 23 delay) n := by
  obtain ⟨n,h,u⟩ := unbounded (a:=27) (d:=23) (s:=19683) (by decide) (by decide)
    27 delay (lower+27)
  have hl : ∃ t, n=27+2^23*t := by
    have := u.2.1
    have := Nat.mod_add_div n (2^23)
    exact ⟨n/2^23,by omega⟩
  obtain ⟨z,hz,hp⟩ := retained hl (by decide) u.2.2.2.1
  exact ⟨n,by omega,u,z,List.mem_flatMap.mpr ⟨27,List.mem_cons_self,hz⟩,hp⟩

def good : Series := ⟨575,1024,9,16,410,729⟩
example : good.check 2 0 1 0 6 4 := by decide
example : ¬ ({good with gain := 728}).check 2 0 1 0 6 4 := by decide
example : ¬ good.check 2 0 1 0 6 5 := by decide
example : ¬ safe 2 1 := by decide
example (t : Nat) : First (575+1024*t) 10 16 (410+729*t) :=
  (Series.correct (a:=2) (d:=0) (s:=1) (b:=0) (e:=4) (k:=6) (r:=good)
    (by decide) (by decide) t).2.2.2

-- Strictness excludes an equal-price circuit. An inductive invariant
-- cannot simply hide a reachable control.
open Problema.Ranking
example : ¬ passes [0] [⟨0,1,1,0⟩] 1 (fun _ => 0) := by decide
example : ¬ passes [0] [⟨0,0,1,1⟩] 1 (fun _ => 0) := by decide
example : passes [0] [⟨0,0,2,1⟩,⟨1,1,0,1⟩] 1 (fun _ => 0) := by decide
example : follow [⟨0,0,3,4⟩] (0,2) [⟨0,0,3,4⟩] = none := by decide

-- A large value can have a small rank. Finite and infinite repetition
-- are separate obligations even when the map is deterministic.
open Problema.Block
example : ¬ copies collatz [true] 575 7 := by
  rw [capacity (by decide)]; decide +kernel
example : ∀ k, copies collatz [true,false] 1 k :=
  (forever (by decide) (by decide) _).mpr (by decide)
example : ¬ matchesWord collatz 1 [false,true] := by decide
end OrbitChecks

namespace MatchedChecks
open Problema.Fork
def parent : Parent := ⟨⟨15,64⟩,⟨20,81⟩,⟨13,54⟩,4,2⟩
example : parent.check 2 0 1 0 4 := by decide
example : ¬ ({parent with prior := ⟨13,55⟩}).check 2 0 1 0 4 := by decide
example : ¬ ({parent with junction := ⟨21,81⟩}).check 2 0 1 0 4 := by decide
example : ¬ parent.check 2 0 1 0 5 := by decide
example : ¬ (⟨⟨0,2⟩,0,1,⟨10,82⟩⟩ : Branch).check parent := by decide
end MatchedChecks

namespace HistoryChecks

open Problema.History Problema.Completion
def schedule : Plan := [.lift (.tower 2048 6561)] ++ route [true,false,true,false]
example : check schedule 609 := by decide +kernel
example : ¬ check schedule 610 := by decide +kernel
example : ¬ valid [.lift (.scale 2 1)] := by decide
example : ¬ valid [.lift (.tower 1 4)] := by decide
example (n : Nat) :
    ∃ a < 2^(width schedule*n), ∀ x, accept (repeatPlan schedule n) x ↔ x%2^(width schedule*n)=a :=
  unbounded (by decide +kernel) n

def oddClass : Completion.Class := ⟨1,1,1⟩
example : (⟨1,1,6⟩ : Tail).check oddClass 1 := by decide +kernel
example : ¬ (⟨1,1,2⟩ : Tail).check oddClass 1 := by decide +kernel
example : ¬ (⟨1,2,6⟩ : Tail).check oddClass 1 := by decide +kernel
example : ¬ (⟨1,1,6⟩ : Tail).check oddClass 2 := by decide +kernel
example (x : Nat) (p : 0<x) :
    ∃ n ≥ x, Completion.Chain [oddClass,⟨3,2,0⟩] n x ∧ (Links.Reaches n ↔ Links.Reaches x) := by
  obtain ⟨n,b,h⟩ := Completion.close (cs:=[oddClass,⟨3,2,0⟩]) (by decide +kernel) x p
  exact ⟨n,b,h,h.transfer Links.collatz_invariant⟩

end HistoryChecks

namespace WindowChecks
open Problema.Window Problema.Links

def evens : Line := ⟨2,2⟩
def half : Rule := ⟨⟨0,1⟩,1,⟨1,1⟩,0⟩

example : Window.check collatz evens 1 0 [half] := by decide +kernel
example : ¬ Window.check collatz evens 1 0 [] := by decide +kernel
example : ¬ Window.check collatz evens 1 0 [{half with smaller:=⟨1,2⟩}] := by decide +kernel
example : ¬ Window.check collatz evens 1 0 [{half with steps:=0}] := by decide +kernel
-- A correct link on just half the parameters is insufficient.
def partialRule : Rule := ⟨⟨0,2⟩,1,⟨1,2⟩,0⟩
example : (partialRule.link evens).check collatz := by decide +kernel
example : ¬ Window.check collatz evens 1 0 [partialRule] := by decide +kernel

example (D H K : Nat → Prop) :
    (residual (residual D H).feasible K).feasible =
      (residual D (fun t => H t ∨ K t)).feasible := Window.refine ..

-- Recursive coverage on an unbounded family, with a different meeting
-- time for each member. Only powers of two are used in this example.
example (n : Nat) : ∃ j, collatz.walk (2^n) j=1 := by
  refine Window.recursive (D:=fun _ => True) (done:=fun k (_ : Unit) => k=0)
    (P:=fun k => ∃ j, collatz.walk (2^k) j=1) id ?_ ?_ n trivial
  · rintro _ _ _ rfl; exact ⟨0,rfl⟩
  rintro k ⟨_,miss⟩
  cases k with
  | zero => exact False.elim (miss ⟨(),rfl⟩)
  | succ k =>
    refine ⟨k,trivial,Nat.lt_succ_self k,?_⟩
    rintro ⟨j,h⟩
    have step : collatz.walk (2^(k+1)) 1 = 2^k := by
      rw [Map.walk,Map.walk,Map.step,Nat.pow_succ,Nat.mul_mod_left,ite_eq_left rfl,
        Nat.mul_div_cancel _ (by decide : 0<2)]
    exact ⟨1+j,by rw [Block.add,step,h]⟩
end WindowChecks
