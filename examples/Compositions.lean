import Problema

open Problema Problema.Standard Problema.Lattice

/- Run with 'lake env lean examples/Compositions.lean'. In each case the
   program generates both a transformed statement and its checked answers. -/

-- Translate a band, then introduce the square of the new coordinate.
def band := (Expr.meet (.le (-1) 0) (.le 1 4), (3 : Int))
def decorate : Steps Int (Int × Int) :=
  .thenDo (.thenDo .start (.shift 10)) (.define fun x => x * x)

def decorated := decorate.solve (Bands.run band)
example : Verified (decorate.design (Bands.reference band)) decorated :=
  (Bands.composable.2 band _ decorate).1

#guard decorated.answers.count.value == some (some 5)
#guard decorated.answers.max.value == some (14,196)
#guard decorated.answers.prove.value.isNone

-- Replace x by 10 − x. Minimizing the original x selects the
-- greater displayed number. The same program works for every radicand.
def mirrorRoots : Steps Int Int := .thenDo .start (.reflect 10)
def rootsAt (n : Int) := mirrorRoots.solve (Squares.run (n, 2))

#guard (rootsAt 9).answers.min.value == some 13
#guard (rootsAt 9).answers.max.value == some 7
#guard (rootsAt 9).answers.prove.value.isNone
#guard (rootsAt 0).answers.unique.value == some 10
#guard (rootsAt (-1)).answers.one.value.isNone
#guard (rootsAt (-1)).answers.prove.value.isSome

-- Remove the closed interval [1,3] from [0,n]. Reflect the result
-- about 5. The objective and upper bound still refer to the original x.
def gap (n : Int) : Region :=
  .meet (.meet (.le (-1) 0) (.le 1 n)) (.exclude (.meet (.le (-1) (-1)) (.le 1 3)))
def reflectedGap (n : Int) := mirrorRoots.solve (Unions.run (gap n, 3))
example (n : Int) :
    Verified (mirrorRoots.design (Unions.reference (gap n, 3))) (reflectedGap n) :=
  (Unions.composable.2 (gap n, 3) _ mirrorRoots).1
#guard (reflectedGap 5).answers.count.value == some (some 3)
#guard (reflectedGap 5).answers.min.value == some 10
#guard (reflectedGap 5).answers.max.value == some 5
#guard (reflectedGap 5).answers.prove.value.isNone
#guard (reflectedGap 3).answers.unique.value == some 10
#guard (reflectedGap (-1)).answers.one.value.isNone

-- Translate the roots of 2x² − 4x + n = 0 and attach the square
-- of the translated coordinate. The two roots coincide when n = 2.
def translatedRoots (n : Int) := decorate.solve (Quadratics.run ⟨2,-4,n,1⟩)
example (n : Int) :
    Verified (decorate.design (Quadratics.reference ⟨2,-4,n,1⟩)) (translatedRoots n) :=
  (Quadratics.composable.2 ⟨2,-4,n,1⟩ _ decorate).1
#guard (translatedRoots 0).answers.max.value == some (12,144)
#guard (translatedRoots 2).answers.unique.value == some (11,121)
#guard (translatedRoots 3).answers.one.value.isNone

-- Reflect all exact integer roots, then record the square of the displayed value.
def powerDesign : Steps Int (Int × Int) :=
  .thenDo mirrorRoots (.define fun x => x * x)
def powerAt (m n : Int) := powerDesign.solve (Powers.run ⟨m,n,0⟩)
example (m n : Int) :
    Verified (powerDesign.design (Powers.reference ⟨m,n,0⟩)) (powerAt m n) :=
  (Powers.composable.2 ⟨m,n,0⟩ _ powerDesign).1
#guard (powerAt 4 16).answers.min.value == some (12,144)
#guard (powerAt 4 16).answers.max.value == some (8,64)
#guard (powerAt (-3) (-1)).answers.unique.value == some (11,121)

-- Restriction before and after a product. Reorder the fields without
-- changing the cost, even though several feasible rows have the same cost.
def menu : Products.Input (Int × Bool) :=
  ⟨.product (.filter (.range 0 5) (fun x => x % 2 == 0)) (.items [true,false] (by decide)),
   fun (x,b) => b || x != 0, Prod.fst, fun (x,_) => decide (x ≤ 4)⟩
def reorder : Steps (Int × Bool) (Bool × Int) := .thenDo .start .swap
def choices := reorder.solve (Products.run menu)

#guard choices.answers.count.value == some (some 5)
#guard choices.answers.min.value == some (true,0)
#guard choices.answers.prove.value.isSome

-- The two columns below stand for pack counts. Equalities are zero forms,
-- inequalities are nonpositive forms. Membership is decided before solving.
def x : Form 2 := .var 0
def y : Form 2 := .var 1
def packs (n : Int) : System 2 0 :=
  ⟨[((x.scale 2).add (y.scale 3)).sub (.const n)], [x.scale (-1), y.scale (-1)], Fin.elim0⟩

def showTotal : Steps (Row 2) (Row 2 × Int) :=
  .thenDo .start (.define fun v => v 0 + v 1)

def plan (n : Int) :=
  let s := packs n
  if h : Thin (equations s.equalities) then
    let a := (showTotal.solve (Lines.run ⟨s,x.add y,[x.sub (.const 5)],h⟩)).answers
    some (a.count.value, a.min.value.map fun (v,t) => (v 0,v 1,t))
  else none

#guard plan 1000000 == some (some (some 166667), some (2,333332,333334))
#guard plan 1 == some (some (some 0), none)
#guard plan 0 == some (some (some 1), some (0,0,0))

-- The first coordinate implies the second. Recording their parity
-- adds a bit but each old assignment still has exactly one image.
def implication : Booleans.Input 2 :=
  ⟨fun e => !(e 1) || e 0, [2,-3], fun e => e 0⟩
def parity : Steps (Logic.Bits 2) (Logic.Bits 2 × Bool) :=
  .thenDo .start (.define fun x => x.1 != x.2.1)
def annotated := parity.solve (Booleans.run implication)

example : Verified (parity.design (Booleans.reference implication)) annotated :=
  ((Booleans.composable 2).2 implication _ parity).1

#guard annotated.answers.count.value == some (some 3)
#guard annotated.answers.unique.value.isNone
#guard annotated.answers.prove.value.isNone
#guard annotated.answers.min.value.map Prod.snd == some true

-- Choose exactly two of three members, then display the complement too.
def pairs : Standard.Sets.Input [(3,1)] :=
  ⟨fun x => decide (Problema.Sets.size x.1 = 2),
   fun x => bif x.1 0 0 then -1 else 0,
   fun x => x.1 0 0⟩
def withComplement : Steps (Problema.Sets.Values [(3,1)])
    (Problema.Sets.Values [(3,1)] × Problema.Sets.Grid 3 1) :=
  .thenDo .start (.define fun x => Problema.Sets.compl x.1)
def annotatedPairs := withComplement.solve (Standard.Sets.run pairs)

example : Verified (withComplement.design (Standard.Sets.reference pairs)) annotatedPairs :=
  ((Standard.Sets.composable [(3,1)]).2 pairs _ withComplement).1

#guard annotatedPairs.answers.count.value == some (some 3)
#guard annotatedPairs.answers.prove.value.isNone
#guard annotatedPairs.answers.min.value.map (fun x => x.2 0 0) == some false

-- Precolor vertex zero of a triangle. Record the color classes as a
-- derived relation, keeping the cost and claim on the original function.
def triangle : Colorings.Input 3 3 :=
  ⟨fun i j => decide (i < j), fun f => decide (f 0 = 0),
    fun f => (f 1).val, fun f => decide (f 1 = 1)⟩
def withClasses : Steps (Fin 3 → Fin 3)
    ((Fin 3 → Fin 3) × Problema.Sets.Grid 3 3) :=
  .thenDo .start (.define fun f => Problema.Sets.inverse (Coloring.paint f))
def colored := withClasses.solve (Colorings.run triangle)

example : Verified (withClasses.design (Colorings.reference triangle)) colored :=
  ((Colorings.composable 3 3).2 triangle _ withClasses).1

#guard colored.answers.count.value == some (some 2)
#guard colored.answers.min.value.map (fun x => x.1 1) == some 1
#guard colored.answers.max.value.map (fun x => x.1 1) == some 2
#guard colored.answers.prove.value.isNone

-- Arrange AAB. Adding the set of A positions must still give three answers.
def letters : Arrangements.Input 3 2 :=
  ⟨fun c => if c = 0 then 2 else 1, fun _ => true,
   fun f => if f 0 = 1 then -1 else 0, fun f => decide (f 2 = 1)⟩
def withPositions : Steps (Fin 3 → Fin 2) ((Fin 3 → Fin 2) × Problema.Sets.Grid 3 1) :=
  .thenDo .start (.define fun f => Problema.Sets.row (Problema.Sets.inverse (Coloring.paint f)) 0)
def arranged := withPositions.solve (Arrangements.run letters)

example : Verified (withPositions.design (Arrangements.reference letters)) arranged :=
  ((Arrangements.composable 3 2).2 letters _ withPositions).1

#guard arranged.answers.count.value == some (some 3)
#guard arranged.answers.min.value.map (fun x => x.1 0) == some 1
#guard arranged.answers.max.value.map (fun x => x.2 0 0) == some true
#guard arranged.answers.prove.value.isNone

-- With two vertices, precisely eight directed graphs connect 0 to 1.
-- Recording all reachable pairs must not introduce new path witnesses.
def networks : Graphs.Input [(2,2)] :=
  ⟨.reaches (fun x => x.1) 0 1, fun x => Problema.Sets.size x.1,
    .acyclic (fun x => x.1)⟩
def withClosure : Steps (Problema.Sets.Values [(2,2)])
    (Problema.Sets.Values [(2,2)] × Problema.Sets.Grid 2 2) :=
  .thenDo .start (.define fun x => Graph.paths x.1)
def reachable := withClosure.solve (Graphs.run networks)

example : Verified (withClosure.design (Graphs.reference networks)) reachable :=
  ((Graphs.composable [(2,2)]).2 networks _ withClosure).1

#guard reachable.answers.count.value == some (some 8)
#guard reachable.answers.min.value.map (fun x => Problema.Sets.size x.2) == some 1
#guard reachable.answers.max.value.map (fun x => Problema.Sets.size x.2) == some 4
#guard reachable.answers.prove.value.isNone

-- Two labeled channels can each deliver one unit. Record the net shipment.
def channels : Network.Arcs 2 2 := fun _ => (0,1)
def shipment : Networks.Input [(2,1)] :=
  ⟨.flow (fun x => x.1) channels 0 1 (some 1),
    fun x => if x.1 0 0 then 3 else 5, .atom (fun x => x.1 0 0)⟩
def withSource : Steps (Problema.Sets.Values [(2,1)])
    (Problema.Sets.Values [(2,1)] × Int) :=
  .thenDo .start (.define fun x => Network.net x.1 channels 0)
def shipped := withSource.solve (Networks.run shipment)

example : Verified (withSource.design (Networks.reference shipment)) shipped :=
  ((Networks.composable [(2,1)]).2 shipment _ withSource).1

#guard shipped.answers.count.value == some (some 2)
#guard shipped.answers.min.value.map (fun x => x.1.1 0 0) == some true
#guard shipped.answers.max.value.map Prod.snd == some 1
#guard shipped.answers.prove.value.isNone

-- Record the reduced denominator alongside a rational, then put it first.
-- The minimum and maximum still compare the original fractions.
def withDenominator : Steps Rat (Nat × Rat) :=
  .thenDo (.thenDo .start (.define Rat.den)) .swap
def quotients (n : Int) : Rationals.Input :=
  ⟨[.div (.int 1) (.int n), .div (.int 2) (.int (2*n)), .div (.int n) (.int n)], .int n⟩
def fractionsAt (n : Int) := withDenominator.solve (Rationals.run (quotients n))
example (n : Int) :
    Verified (withDenominator.design (Rationals.reference (quotients n))) (fractionsAt n) :=
  (Rationals.composable.2 (quotients n) _ withDenominator).1
#guard (fractionsAt 0).answers.one.value.isNone
#guard (fractionsAt 1).answers.unique.value == some (1,1)
#guard (fractionsAt (-2)).answers.count.value == some (some 2)
#guard (fractionsAt (-2)).answers.min.value == some (2, Rat.mk' (-1) 2)
#guard (fractionsAt (-2)).answers.max.value == some (1,1)
#guard (fractionsAt (-2)).answers.prove.value.isNone

-- An amount of 180 delivered over x hours has rate n/2. Keep the
-- denominator of the recovered duration as a derived coordinate.
def duration (n : Int) : Ratios.Input :=
  .formula (.ratio (some 0) (some 180) (some 1) (some 0) (some (Rat.ofInt n / 2))) (some (5/2))
def durationAt (n : Int) := withDenominator.solve (Ratios.run (duration n))
example (n : Int) :
    Verified (withDenominator.design (Ratios.reference (duration n))) (durationAt n) :=
  (Ratios.composable.2 (duration n) _ withDenominator).1
#guard (durationAt 135).answers.unique.value == some (3, Rat.mk' 8 3)
#guard (durationAt 135).answers.prove.value.isNone
#guard (durationAt 160).answers.unique.value == some (4, Rat.mk' 9 4)
#guard (durationAt 160).answers.prove.value.isSome
#guard (durationAt 0).answers.count.value == some (some 0)

-- Either of two fair coins can land heads. Given at least one head,
-- a particular coin has probability 2/3 of heads. The coins cease to
-- be independent in that conditional space.
def firstHead : Probability.Event := fun i => i == 0 || i == 1
def secondHead : Probability.Event := fun i => i == 0 || i == 2
def anyHead : Probability.Event := fun i => firstHead i || secondHead i
def coins : Events.Input :=
  ⟨[some 1,some 1,some 1,some 1], [.chance firstHead anyHead,
    .independent firstHead secondHead Probability.whole,
    .independent firstHead secondHead anyHead], some (2/3)⟩
def tosses := withDenominator.solve (Events.run coins)
example : Verified (withDenominator.design (Events.reference coins)) tosses :=
  (Events.composable.2 coins _ withDenominator).1
#guard tosses.answers.one.value == some (3, Rat.mk' 2 3)
#guard tosses.answers.count.value == some (some 3)
#guard tosses.answers.min.value == some (1,0)
#guard tosses.answers.max.value == some (1,1)
#guard tosses.answers.prove.value.isNone

-- Two equally likely measurements differ by one. A common shift of
-- arbitrary size leaves the variance and reversed covariance unchanged.
def adjacent (n : Int) : Moments.Input :=
  let x := [some (Rat.ofInt n), some (Rat.ofInt (n+1))]
  ⟨[some 1,some 1], [.variance x,.covariance x x.reverse], some 0⟩
def dispersion (n : Int) := withDenominator.solve (Moments.run (adjacent n))
example (n : Int) :
    Verified (withDenominator.design (Moments.reference (adjacent n))) (dispersion n) :=
  (Moments.composable.2 (adjacent n) _ withDenominator).1
#guard (dispersion (10^30)).answers.min.value == some (4, Rat.mk' (-1) 4)
#guard (dispersion (10^30)).answers.max.value == some (4, Rat.mk' 1 4)
#guard (dispersion (10^30)).answers.prove.value.isNone

-- The minimum mean squared error stays fixed when all weights double.
-- The weighted sum of squared residuals doubles. Keep both denominators.
def noisyLine (w : Rat) : Regressions.Input :=
  .line [some w,some (2*w),some w] [some 0,some 1,some 2] [some 0,some 0,some 3]
    [.mse,.rss] (some 3)
def errorsAt (w : Rat) := withDenominator.solve (Regressions.run (noisyLine w))
example (w : Rat) :
    Verified (withDenominator.design (Regressions.reference (noisyLine w))) (errorsAt w) :=
  (Regressions.composable.2 (noisyLine w) _ withDenominator).1
#guard (errorsAt 0).answers.one.value.isNone
#guard (errorsAt 1).answers.min.value == some (16, Rat.mk' 9 16)
#guard (errorsAt 1).answers.max.value == some (4, Rat.mk' 9 4)
#guard (errorsAt 2).answers.min.value == some (16, Rat.mk' 9 16)
#guard (errorsAt 2).answers.max.value == some (2, Rat.mk' 9 2)
#guard (errorsAt 2).answers.prove.value.isNone

-- Carry the denominator of each reachable sample mean into the answer.
def twoDraws (w : Rat) : Estimators.Input :=
  ⟨.average 2 (.sample [some 1,some w] [some 0,some 1]), [.support], some (1/2)⟩
def meansAt (w : Rat) := withDenominator.solve (Estimators.run (twoDraws w))
example (w : Rat) :
    Verified (withDenominator.design (Estimators.reference (twoDraws w))) (meansAt w) :=
  (Estimators.composable.2 (twoDraws w) _ withDenominator).1
#guard (meansAt (-1)).answers.one.value.isNone
#guard (meansAt 0).answers.unique.value == some (1,0)
#guard (meansAt 3).answers.count.value == some (some 3)
#guard (meansAt 3).answers.prove.value.isNone

namespace InvertedTests
open Problema Problema.Standard

-- Keep the denominator of each success probability compatible with the
-- observed count in two independent trials.
def trials (p : Rat) : Inference.Model :=
  ⟨some p,.draws (· + ·) 2 (.sample [some (1-p),some p] [some 0,some 1])⟩
def test (k : Rat) : Inferences.Input :=
  ⟨Inference.lower,some (1/2),[trials (1/2),trials (3/4)],[.confidence (some k)],some (1/2)⟩
def annotate : Steps Rat (Nat × Rat) :=
  .thenDo (.thenDo .start (.define Rat.den)) .swap
def retained (k : Rat) := annotate.solve (Inferences.run (test k))
example (k : Rat) : Verified (annotate.design (Inferences.reference (test k))) (retained k) :=
  (Inferences.composable.2 (test k) _ annotate).1
#guard (retained 0).answers.one.value.isNone
#guard (retained 1).answers.unique.value == some (2,Rat.mk' 1 2)
#guard (retained 2).answers.count.value == some (some 2)
#guard (retained 2).answers.prove.value.isNone

end InvertedTests

namespace OddSums
open Problema Problema.Standard

-- Δ(i²) and 2i+1 give the same total at every length.
def sums (n : Nat) : Summations.Input :=
  ⟨[(n, some (.delta fun i => (i : Rat)^2)), (n, some (.grid 1 2 1 [0,1]))],
    some ((n : Rat)^2)⟩
def attach : Steps Rat (Int × Rat) :=
  .thenDo (.thenDo .start (.define Rat.num)) .swap
def result (n : Nat) := attach.solve (Summations.run (sums n))
example (n : Nat) : Verified (attach.design (Summations.reference (sums n))) (result n) :=
  (Summations.composable.2 (sums n) _ attach).1
#guard (result 0).answers.unique.value == some (0,0)
#guard (result (10^30)).answers.unique.value == some ((10 : Int)^60,(10 : Rat)^60)
#guard (result (10^30)).answers.prove.value.isSome

end OddSums

namespace CoordinateExample
open Problema Problema.Standard

-- Read both coordinates of the unique intersection of x = 1 and x + ny = 3.
-- Keep the reduced denominator alongside each distinct coordinate.
def axes (n : Rat) : Coordinates.Input :=
  let p := Coordinate.Construction.intersection (some (.line 1 0 1)) (some (.line 1 n 3))
  ⟨[.abscissa p,.ordinate p],some 1⟩
def pair : Steps Rat (Nat × Rat) := .thenDo (.thenDo .start (.define Rat.den)) .swap
def result (n : Rat) := pair.solve (Coordinates.run (axes n))
example (n : Rat) : Verified (pair.design (Coordinates.reference (axes n))) (result n) :=
  (Coordinates.composable.2 (axes n) _ pair).1
#guard (result 0).answers.one.value.isNone
#guard (result 2).answers.unique.value == some (1,1)
#guard (result 3).answers.all.value.isSome
#guard (result 3).answers.count.value == some (some 2)
#guard (result 3).answers.min.value == some (3,Rat.mk' 2 3)
#guard (result 3).answers.max.value == some (1,1)
#guard (result 3).answers.prove.value.isSome
#guard (match (result 3).answers.classify.value with | some .boundedMany => true | _ => false)

end CoordinateExample

namespace MatrixComponents

open Problema Problema.Standard

-- Distinct components of the solution of x + y = 2 and n y = 2.
def system (n : Rat) : Matrices.Input :=
  let a := Matrix.Expr.literal 2 2 [[some 1,some 1],[some 0,some n]]
  let b := Matrix.Expr.literal 2 1 [[some 2],[some 2]]
  ⟨[.entries (.mul (.inverse a) b)], some 1⟩

def decorate : Steps Rat (Nat × Rat) :=
  .thenDo (.thenDo .start (.define Rat.den)) .swap
def components (n : Rat) := decorate.solve (Matrices.run (system n))
example (n : Rat) : Verified (decorate.design (Matrices.reference (system n))) (components n) :=
  (Matrices.composable.2 (system n) _ decorate).1
#guard (components 0).answers.one.value.isNone
#guard (components 2).answers.unique.value == some (1,1)
#guard (components 4).answers.min.value == some (2,1/2)
#guard (components 4).answers.max.value == some (2,3/2)
#guard (components 4).answers.prove.value.isNone

end MatrixComponents

namespace PolynomialExample
open Problema Problema.Standard

-- In (X + rY)² compare the mixed coefficient with the value at (1, 0).
def square (r : Rat) : Polynomials.Input :=
  ⟨2, some (.pow (.add (.monomial ⟨[1,0], by decide⟩)
    (.mul (.const r) (.monomial ⟨[0,1], by decide⟩))) 2),
    [.coefficient ⟨[1,1], by decide⟩, .evaluate [some 1,some 0]], some 1⟩
def attach : Steps Rat (Nat × Rat) := .thenDo (.thenDo .start (.define Rat.den)) .swap
def result (r : Rat) := attach.solve (Polynomials.run (square r))
example (r : Rat) :
    Verified (attach.design (Polynomials.reference (square r))) (result r) :=
  (Polynomials.composable.2 (square r) _ attach).1

#guard (result (1/2)).answers.unique.value == some (1,1)
#guard (result (3/4)).answers.count.value == some (some 2)
#guard (result (3/4)).answers.max.value == some (2,3/2)
#guard (result (3/4)).answers.prove.value.isNone

end PolynomialExample

namespace FibonacciObservations
open Problema Problema.Standard

-- Keep the denominator alongside each coordinate of a Fibonacci state.
def sample (n : Nat) : Recurrences.Input :=
  ⟨[some 0,some 1], [[some 0,some 0,some 1],[some 0,some 1,some 1]],
    [(n,[some 0,some 1,some 0]), (n,[some 0,some 0,some 1])], some 21⟩
def decorate : Steps Rat (Nat × Rat) :=
  .thenDo (.thenDo .start (.define Rat.den)) .swap
def result (n : Nat) := decorate.solve (Recurrences.run (sample n))

example (n : Nat) : Verified (decorate.design (Recurrences.reference (sample n))) (result n) :=
  (Recurrences.composable.2 (sample n) _ decorate).1
#guard (result 8).answers.one.value == some (1,21)
#guard (result 1).answers.unique.value == some (1,1)
#guard (result 8).answers.all.value.isSome
#guard (result 8).answers.count.value == some (some 2)
#guard (result 8).answers.min.value == some (1,21)
#guard (result 8).answers.max.value == some (1,34)
#guard (result 8).answers.prove.value.isNone
#guard (match (result 8).answers.classify.value with | some .boundedMany => true | _ => false)

end FibonacciObservations

namespace GroupCoverage
open Problema Problema.Standard

-- Two overlapping groups. A letter 1 hits both. Keep a second
-- coordinate recording how many of the ordered pairs remain.
def pairs (m : Rat) : Counts.Input :=
  ⟨some m, [[some 0,some 1],[some 1,some 2]],
    [⟨.words,2,some 2⟩,⟨.injections,2,some 2⟩], some 6⟩
def complement (m : Rat) : Steps Rat (Rat × Rat) :=
  .thenDo (.thenDo .start (.define (fun x => m*m - x))) .swap
def totals (m : Rat) := (complement m).solve (Counts.run (pairs m))
example (m : Rat) :
    Verified ((complement m).design (Counts.reference (pairs m))) (totals m) :=
  (Counts.composable.2 (pairs m) _ (complement m)).1
#guard (totals (-1)).answers.one.value.isNone
#guard (totals 1).answers.unique.value == some (1,0)
#guard (totals 3).answers.min.value == some (3,6)
#guard (totals 3).answers.max.value == some (2,7)
#guard (totals 3).answers.prove.value.isNone

end GroupCoverage

namespace GeneratingExample
open Problema Problema.Standard

-- Count partitions into twos and threes, giving every three weight w.
-- Preserve the denominator of each distinct coefficient.
def partitions (w : Rat) : GeneratingFunctions.Input :=
  ⟨.mul (.div (.series [some 1]) (.series [some 1,some 0,some (-1)]))
    (.div (.series [some 1]) (.series [some 1,some 0,some 0,some (-w)])),
    [0,1,6,12], some 3⟩
def annotate : Steps Rat (Nat × Rat) :=
  .thenDo (.thenDo .start (.define Rat.den)) .swap
def totals (w : Rat) := annotate.solve (GeneratingFunctions.run (partitions w))

example (w : Rat) :
    Verified (annotate.design (GeneratingFunctions.reference (partitions w))) (totals w) :=
  (GeneratingFunctions.composable.2 (partitions w) _ annotate).1

#guard (totals 1).answers.count.value == some (some 4)
#guard (totals 1).answers.prove.value.isSome
#guard (totals 2).answers.prove.value.isNone
#guard (totals (1/2)).answers.max.value == some (16, Rat.mk' 21 16)

end GeneratingExample

namespace MixtureQueries
open Problema Problema.Standard

-- With probability 1/(1+w) the wait is zero. Otherwise the wait
-- is uniform from zero to two. Keep each result's denominator.
def waits (w : Rat) : Distributions.Input :=
  ⟨[.atom (some 1) (some 0),.uniform (some w) (some 0) (some 2)],
    [.mass (some 1),.interval false false (some 0) (some 1),.quantile (some (1/2))],
    some (1/2)⟩
def decorate : Steps Rat (Nat × Rat) :=
  .thenDo (.thenDo .start (.define Rat.den)) .swap
def result (w : Rat) := decorate.solve (Distributions.run (waits w))
example (w : Rat) :
    Verified (decorate.design (Distributions.reference (waits w))) (result w) :=
  (Distributions.composable.2 (waits w) _ decorate).1
#guard (result (-1)).answers.one.value.isNone
#guard (result 0).answers.unique.value == some (1,0)
#guard (result 3).answers.count.value == some (some 3)
#guard (result 3).answers.max.value == some (3, Rat.mk' 2 3)
#guard (result 3).answers.prove.value.isNone

end MixtureQueries

namespace TopologyExample

open Problema Problema.Standard

-- Intersect the two subbasic opens to isolate point 1. Points 0 and
-- 3 have identical neighborhoods. Keep the point and its height.
def sublevel (n : Int) : Topologies.Input :=
  ⟨4,[Topology.points [0,1,3],Topology.points [1,2]],
    [.members (.interior (.given (Topology.below (some (Rat.ofInt n))
      [some (-1),some 0,some 1,some 2])))],some 1⟩
def withHeight : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => x-1)
def result (n : Int) := withHeight.solve (Topologies.run (sublevel n))
example (n : Int) :
    Verified (withHeight.design (Topologies.reference (sublevel n))) (result n) :=
  (Topologies.composable.2 (sublevel n) _ withHeight).1
#guard (result (-1)).answers.one.value.isNone
#guard (result 0).answers.unique.value == some (1,0)
#guard (result 1).answers.all.value.isSome
#guard (result 1).answers.count.value == some (some 2)
#guard (result 1).answers.min.value == some (1,0)
#guard (result 1).answers.max.value == some (2,1)
#guard (result 1).answers.prove.value.isNone
#guard (match (result 1).answers.classify.value with | some .boundedMany => true | _ => false)

end TopologyExample

namespace CoupledCoordinates
open Problema Problema.Standard

-- x + y = 2 and x + (1 + n)y = 3. Pair each reported coordinate
-- with its complement to recover both coordinates in either order.
def equations (n : Rat) : FieldSystems.Input :=
  ⟨2, [[some 2,some 1,some 1],[some 3,some 1,some (1+n)]],
    [.solution 0,.solution 1], some 1⟩
def complement : Steps Rat (Rat × Rat) := .thenDo .start (.define (fun x => 2-x))
def result (n : Rat) := complement.solve (FieldSystems.run (equations n))
example (n : Rat) :
    Verified (complement.design (FieldSystems.reference (equations n))) (result n) :=
  (FieldSystems.composable.2 (equations n) _ complement).1
#guard (result 0).answers.one.value.isNone
#guard (result 1).answers.unique.value == some (1,1)
#guard (result 2).answers.all.value.isSome
#guard (result 2).answers.count.value == some (some 2)
#guard (result 2).answers.min.value == some (1/2,3/2)
#guard (result 2).answers.max.value == some (3/2,1/2)
#guard (result 2).answers.prove.value.isNone
#guard (match (result 2).answers.classify.value with | some .boundedMany => true | _ => false)

end CoupledCoordinates

namespace SubspaceExample
open Problema Problema.Standard

-- Keep the denominator of each available basis entry as a new coordinate.
def orderedBasis (t : Rat) : Subspaces.Input :=
  ⟨3, [[some 1,some 1,some 0],[some 0,some t,some 0],[some 0,some 0,some (t*(t-1))]],
    [.basis 1 1,.basis 2 2],some 1⟩
def decorate : Steps Rat (Nat × Rat) := .thenDo (.thenDo .start (.define Rat.den)) .swap
def result (t : Rat) := decorate.solve (Subspaces.run (orderedBasis t))

example (t : Rat) :
    Verified (decorate.design (Subspaces.reference (orderedBasis t))) (result t) :=
  (Subspaces.composable.2 (orderedBasis t) _ decorate).1
#guard (result 0).answers.one.value.isNone
#guard (result 1).answers.unique.value == some (2, Rat.mk' 1 2)
#guard (result 2).answers.all.value.isSome
#guard (result 2).answers.count.value == some (some 2)
#guard (result 2).answers.min.value == some (1,1)
#guard (result 2).answers.max.value == some (1,2)
#guard (result 2).answers.prove.value.isNone
#guard (match (result 2).answers.classify.value with | some .boundedMany => true | _ => false)

end SubspaceExample

namespace SpectralExample

open Problema Problema.Standard

-- Attach the square of each rational eigenvalue of [0 1; n 0].
def input (n : Rat) : Spectra.Input :=
  ⟨[[some 0,some 1],[some n,some 0]], [.eigenvalues], some 1⟩
def decorate : Steps Rat (Rat × Rat) := .thenDo .start (.define fun t => t*t)
def result (n : Rat) := decorate.solve (Spectra.run (input n))
example (n : Rat) : Verified (decorate.design (Spectra.reference (input n))) (result n) :=
  (Spectra.composable.2 (input n) _ decorate).1
#guard (result 2).answers.one.value.isNone
#guard (result 0).answers.unique.value == some (0,0)
#guard (result 9).answers.all.value.isSome
#guard (result 9).answers.count.value == some (some 2)
#guard (result 9).answers.min.value == some (-3,9)
#guard (result 9).answers.max.value == some (3,9)
#guard (result 9).answers.prove.value.isNone
#guard (match (result 9).answers.classify.value with | some .boundedMany => true | _ => false)

end SpectralExample

namespace FactorExample

open Problema Problema.Standard

-- In n(X−1)² the orders at 1 and n may coincide. Pair each finite
-- multiplicity with the remaining degree after removing those factors.
def roots (n : Rat) : Factorizations.Input :=
  ⟨[some n,some (-2*n),some n],[.multiplicity (some 1),.multiplicity (some n)],some (3-n)⟩
def annotate : Steps Rat (Rat × Rat) :=
  .thenDo (.thenDo .start (.define (fun m => 2-m))) .swap
def result (n : Rat) := annotate.solve (Factorizations.run (roots n))
example (n : Rat) : Verified (annotate.design (Factorizations.reference (roots n))) (result n) :=
  (Factorizations.composable.2 (roots n) _ annotate).1

#guard (result 0).answers.one.value.isNone
#guard (result 1).answers.unique.value == some (0,2)
#guard (result 1).answers.prove.value.isSome
#guard (result 2).answers.all.value.isSome
#guard (result 2).answers.count.value == some (some 2)
#guard (result 2).answers.min.value == some (2,0)
#guard (result 2).answers.max.value == some (0,2)
#guard (result 2).answers.prove.value.isNone
#guard (match (result 2).answers.classify.value with | some .boundedMany => true | _ => false)

end FactorExample

namespace CubicRoots
open Problema Problema.Standard

-- Attach the reduced denominator to each rational root of 2x³ − 3nx² + n.
def cubic (n : Rat) : PolynomialRoots.Input :=
  ⟨[(.rational,[some n,some 0,some (-3*n),some 2])],some 0⟩
def annotate : Steps Rat (Nat × Rat) :=
  .thenDo (.thenDo .start (.define Rat.den)) .swap
def result (n : Rat) := annotate.solve (PolynomialRoots.run (cubic n))
example (n : Rat) : Verified (annotate.design (PolynomialRoots.reference (cubic n))) (result n) :=
  (PolynomialRoots.composable.2 (cubic n) _ annotate).1

#guard (result 2).answers.one.value.isNone
#guard (result 0).answers.unique.value == some (1,0)
#guard (result 1).answers.count.value == some (some 2)
#guard (result 1).answers.min.value == some (2,-1/2)
#guard (result 1).answers.prove.value.isNone

end CubicRoots

namespace RingColorings
open Problema Problema.Standard

-- Keep each count alongside the difference from the number of labeled words.
def rings (k : Rat) : Orbits.Input :=
  ⟨[.ring .necklaces 6 (some k), .ring .bracelets 6 (some k)], some 13⟩
def annotate (k : Rat) : Steps Rat (Rat × Rat) :=
  .thenDo (.thenDo .start (.define (fun x => k^6 - x))) .swap
def result (k : Rat) := (annotate k).solve (Orbits.run (rings k))

example (k : Rat) : Verified ((annotate k).design (Orbits.reference (rings k))) (result k) :=
  (Orbits.composable.2 (rings k) _ (annotate k)).1
#guard (result (-1)).answers.one.value.isNone
#guard (result 1).answers.unique.value == some (0,1)
#guard (result 2).answers.all.value.isSome
#guard (result 2).answers.count.value == some (some 2)
#guard (result 2).answers.min.value == some (51,13)
#guard (result 2).answers.max.value == some (50,14)
#guard (result 2).answers.prove.value.isNone
#guard (match (result 2).answers.classify.value with | some .boundedMany => true | _ => false)

end RingColorings

namespace ComponentExample

open Problema Problema.Standard

-- At threshold 1 the two endpoints form separate components. At 2
-- the middle point enters and the least index of the merged class is 0.
def levels (n : Int) : Connectivity.Input :=
  ⟨3,[Topology.points [0,1], Topology.points [1,2]],
    Topology.below (some (Rat.ofInt n)) [some 0,some 2,some 1],
    [.representatives],some 1⟩
def withHeight : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => x / 2)
def result (n : Int) := withHeight.solve (Connectivity.run (levels n))
example (n : Int) :
    Verified (withHeight.design (Connectivity.reference (levels n))) (result n) :=
  (Connectivity.composable.2 (levels n) _ withHeight).1
#guard (result (-1)).answers.one.value.isNone
#guard (result 0).answers.unique.value == some (0,0)
#guard (result 1).answers.all.value.isSome
#guard (result 1).answers.count.value == some (some 2)
#guard (result 1).answers.min.value == some (0,0)
#guard (result 1).answers.max.value == some (2,1)
#guard (result 1).answers.prove.value.isNone
#guard (match (result 1).answers.classify.value with | some .boundedMany => true | _ => false)
#guard (result 2).answers.unique.value == some (0,0)

end ComponentExample

namespace HomeomorphismExample

open Problema Problema.Standard

-- At zero the sublevel contains both 0 and 1. Away from zero it
-- isolates one of them. Record the square of each possible target.
def possible (n : Int) : Homeomorphisms.Input :=
  ⟨3, [Topology.below (some 0) [some (Rat.ofInt n), some (-Rat.ofInt n), some 1]].mapM id,
    [.images 3 (some [Topology.points [0]]) 0], some 1⟩
def withSquare : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => x*x)
def result (n : Int) := withSquare.solve (Homeomorphisms.run (possible n))
example (n : Int) :
    Verified (withSquare.design (Homeomorphisms.reference (possible n))) (result n) :=
  (Homeomorphisms.composable.2 (possible n) _ withSquare).1
#guard (result 0).answers.one.value.isNone
#guard (result (-1)).answers.unique.value == some (0,0)
#guard (result 1).answers.all.value.isSome
#guard (result 1).answers.count.value == some (some 2)
#guard (result 1).answers.min.value == some (1,1)
#guard (result 1).answers.max.value == some (2,4)
#guard (result 1).answers.prove.value.isNone
#guard (match (result 1).answers.classify.value with | some .boundedMany => true | _ => false)

end HomeomorphismExample

namespace FirstOrderExample

open Problema Problema.Standard

-- A selection may contain only points whose score is positive.
def eligible (n : Int) : FirstOrder.Input :=
  ⟨3,[⟨1,[.fixed (some (Rat.ofInt n)), .fixed (some (Rat.ofInt (n-1))),
       .fixed (some (Rat.ofInt (n-2)))],rfl⟩, ⟨1,[.hole,.hole,.hole],rfl⟩],
   [.univ (.imp (.atom ⟨1,of_decide_eq_true rfl⟩ [.bound 0] rfl) (.atom ⟨0,of_decide_eq_true rfl⟩ [.bound 0] rfl))],
   [.witnesses (.atom ⟨1,of_decide_eq_true rfl⟩ [.bound 0] rfl)],some (1/2)⟩

def scored (n : Int) : Steps Rat (Rat × Rat) :=
  .thenDo .start (.define fun x => Rat.ofInt n - x)
def result (n : Int) := (scored n).solve (FirstOrder.run (eligible n))
example (n : Int) :
    Verified ((scored n).design (FirstOrder.reference (eligible n))) (result n) :=
  (FirstOrder.composable.2 (eligible n) _ (scored n)).1
#guard (result 0).answers.one.value.isNone
#guard (result 1).answers.unique.value == some (0,1)
#guard (result 3).answers.all.value.isSome
#guard (result 3).answers.count.value == some (some 3)
#guard (result 3).answers.min.value == some (0,3)
#guard (result 3).answers.max.value == some (2,1)
#guard (result 3).answers.prove.value.isNone
#guard (match (result 3).answers.classify.value with | some .boundedMany => true | _ => false)

end FirstOrderExample

namespace SolidExample
open Problema Problema.Standard

-- Join two unit cubes, shifting the second along x. Store the exact
-- denominator as an extra coordinate of each quantitative answer.
def joined (d : Rat) : Solids.Input :=
  let cube (x : Rat) : Solid.Expr := .box ⟨⟨x,x+1⟩,⟨0,1⟩,⟨0,1⟩⟩
  let s := some (Solid.Expr.combine .union (cube 0) (cube d))
  ⟨[.volume s,.surface s],some 10⟩
def decorate : Steps Rat (Nat × Rat) := .thenDo (.thenDo .start (.define Rat.den)) .swap
def result (d : Rat) := decorate.solve (Solids.run (joined d))
example (d : Rat) :
    Verified (decorate.design (Solids.reference (joined d))) (result d) :=
  (Solids.composable.2 (joined d) _ decorate).1
#guard (result 0).answers.one.value == some (1,1)
#guard (result 1).answers.unique.value.isNone
#guard (result 1).answers.all.value.isSome
#guard (result 1).answers.count.value == some (some 2)
#guard (result (1/2)).answers.min.value == some (2,Rat.mk' 3 2)
#guard (result 1).answers.max.value == some (1,10)
#guard (result 1).answers.prove.value.isSome
#guard (result 2).answers.prove.value.isNone
#guard (match (result 1).answers.classify.value with | some .boundedMany => true | _ => false)

end SolidExample

namespace RegionExample
open Problema Problema.Standard

-- Allocate at most n units to two bins with capacity four each.
-- Record the budget left after filling the first bin to each extreme.
def bins (n : Int) : Regions.Input :=
  ⟨[some 0,some 0],[some 4,some 4],some 0,some n,
    [.extremum false [true,false],.extremum true [true,false]],some 2⟩
def remaining (n : Int) : Steps Rat (Rat × Rat) :=
  .thenDo .start (.define fun x => Rat.ofInt n - x)
def result (n : Int) := (remaining n).solve (Regions.run (bins n))
example (n : Int) :
    Verified ((remaining n).design (Regions.reference (bins n))) (result n) :=
  (Regions.composable.2 (bins n) _ (remaining n)).1
#guard (result (-1)).answers.one.value.isNone
#guard (result 0).answers.unique.value == some (0,0)
#guard (result 3).answers.all.value.isSome
#guard (result 3).answers.count.value == some (some 2)
#guard (result 3).answers.min.value == some (0,3)
#guard (result 3).answers.max.value == some (3,0)
#guard (result 3).answers.prove.value.isNone
#guard (match (result 3).answers.classify.value with | some .boundedMany => true | _ => false)

end RegionExample

namespace IntProjectionExample

open Problema Problema.Standard

-- For t ≥ 0, can an integer y satisfy 2t + 1 ≤ y ≤ n?
-- Record the least admissible y alongside each attained endpoint t.
def window (n : Int) : Projections.Input :=
  let t : IntProjection.Term := ⟨none,1,0⟩
  let y : IntProjection.Term := ⟨some 0,0,0⟩
  ⟨some (.ex (.conj (.cmp .ge t ⟨none,0,0⟩)
    (.conj (.cmp .le ⟨none,2,1⟩ y) (.cmp .le y ⟨none,0,n⟩)))), [.least,.greatest],some 2⟩

def withWitness : Steps Rat (Rat × Rat) :=
  .thenDo .start (.define fun t => 2*t+1)
def result (n : Int) := withWitness.solve (Projections.run (window n))
example (n : Int) :
    Verified (withWitness.design (Projections.reference (window n))) (result n) :=
  (Projections.composable.2 (window n) _ withWitness).1

#guard (result 0).answers.one.value.isNone
#guard (result 1).answers.unique.value == some (0,1)
#guard (result 7).answers.all.value.isSome
#guard (result 7).answers.count.value == some (some 2)
#guard (result 7).answers.min.value == some (0,1)
#guard (result 7).answers.max.value == some (3,7)
#guard (result 7).answers.prove.value.isNone
#guard (match (result 7).answers.classify.value with | some .boundedMany => true | _ => false)

end IntProjectionExample

namespace DivisorExample

open Problema Problema.Standard

-- Pair each common divisor of −12 and n in [2,6] with its positive cofactor in 12.
def choices (n : Int) : Divisibility.Input :=
  ⟨[.within .divisor (.scalar (some 2)) 5
      [.scalar (some (-12)),.scalar (some (Rat.ofInt n))]],some 3⟩
def factors : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => 12/x)
def result (n : Int) := factors.solve (Divisibility.run (choices n))
example (n : Int) :
    Verified (factors.design (Divisibility.reference (choices n))) (result n) :=
  (Divisibility.composable.2 (choices n) _ factors).1
#guard (result 5).answers.one.value.isNone
#guard (result 2).answers.unique.value == some (2,6)
#guard (result 2).answers.prove.value.isSome
#guard (result 6).answers.all.value.isSome
#guard (result 6).answers.count.value == some (some 3)
#guard (result 6).answers.min.value == some (2,6)
#guard (result 6).answers.max.value == some (6,2)
#guard (result 6).answers.prove.value.isNone
#guard (match (result 6).answers.classify.value with | some .boundedMany => true | _ => false)

end DivisorExample

namespace SumProductExample
open Problema Problema.Standard

-- Recover both integer coordinates from u + v = 4 and uv = n.
def input (n : Int) : NonlinearSystems.Input :=
  ⟨[some 1,some 4],[[some 0,some 1,some 0,some 0,some 0,some n]],
    [.project (some 1) (some 0) (some 0)],some 2⟩
def recover : Steps Rat (Rat × Rat) := .thenDo .start (.define fun u => 4-u)
def result (n : Int) := recover.solve (NonlinearSystems.run (input n))
example (n : Int) : Verified (recover.design (NonlinearSystems.reference (input n))) (result n) :=
  (NonlinearSystems.composable.2 (input n) _ recover).1

#guard (result 5).answers.one.value.isNone
#guard (result 4).answers.unique.value == some (2,2)
#guard (result 4).answers.prove.value.isSome
#guard (result (-5)).answers.all.value.isSome
#guard (result (-5)).answers.count.value == some (some 2)
#guard (result (-5)).answers.min.value == some (-1,5)
#guard (result (-5)).answers.max.value == some (5,-1)
#guard (result (-5)).answers.prove.value.isNone
#guard (match (result (-5)).answers.classify.value with | some .boundedMany => true | _ => false)

end SumProductExample

namespace QuotientExample
open Problema Problema.Standard

-- Display the common value beside every solution of x/(x−1) = n/(x−1)².
def input (n : Rat) : Equations.Input :=
  ⟨[(.rational,⟨[some 0,some 1],[some (-1),some 1],
    [some n],[some 1,some (-2),some 1]⟩)],some 0⟩
def display : Steps Rat (Rat × Rat) :=
  .thenDo (.thenDo .start (.define (fun x => x/(x-1)))) .swap
def result (n : Rat) := display.solve (Equations.run (input n))
example (n : Rat) : Verified (display.design (Equations.reference (input n))) (result n) :=
  (Equations.composable.2 (input n) _ display).1

#guard (result 1).answers.one.value.isNone
#guard (result 0).answers.unique.value == some (0,0)
#guard (result 2).answers.all.value.isSome
#guard (result 2).answers.count.value == some (some 2)
#guard (result 2).answers.min.value == some (1/2,-1)
#guard (result 2).answers.max.value == some (2,2)
#guard (result 2).answers.prove.value.isNone
#guard (match (result 2).answers.classify.value with | some .boundedMany => true | _ => false)

end QuotientExample

namespace PolySystemExample

open Problema Problema.Standard

-- Solve x² = n and y² = x over the rationals. Keep y and recover x.
def fourth (n : Rat) : PolySystems.Input :=
  ⟨some ⟨[[[(-n,[])],[]], [[(-1,[1])],[]]], [], [(1,[0,1])]⟩, some 0⟩
def recover : Steps Rat (Rat × Rat) := .thenDo .start (.define fun y => y*y)
def result (n : Rat) := recover.solve (PolySystems.run (fourth n))
example (n : Rat) :
    Verified (recover.design (PolySystems.reference (fourth n))) (result n) :=
  (PolySystems.composable.2 (fourth n) _ recover).1

#guard (result (-1)).answers.one.value.isNone
#guard (result 0).answers.unique.value == some (0,0)
#guard (result 16).answers.all.value.isSome
#guard (result 16).answers.count.value == some (some 2)
#guard (result 16).answers.min.value == some (-2,4)
#guard (result 16).answers.max.value == some (2,4)
#guard (result 16).answers.prove.value.isNone
#guard (match (result 16).answers.classify.value with | some .boundedMany => true | _ => false)

end PolySystemExample

namespace PlaneExample
open Problema Problema.Standard

-- Copy onto the horizontal segment of length n and record its height
-- alongside the squared scale. Attach the square of each answer.
def copies (n : Rat) : Planes.Input :=
  let p := fun x y => Plane.Construction.given (some x) (some y)
  let t : Plane.Figure := ⟨p 0 0,p 1 0,p 1 1⟩
  let image := Plane.Construction.transfer false t.a t.b t.c (p 0 0) (p n 0)
  ⟨[.ordinate image,.scalesquared t ⟨p 0 0,p n 0,p n (-n)⟩],some 2⟩
def withSquare : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => x*x)
def result (n : Rat) := withSquare.solve (Planes.run (copies n))
example (n : Rat) : Verified (withSquare.design (Planes.reference (copies n))) (result n) :=
  (Planes.composable.2 (copies n) _ withSquare).1
#guard (result 0).answers.one.value.isNone
#guard (result 1).answers.unique.value == some (1,1)
#guard (result 2).answers.all.value.isSome
#guard (result 2).answers.count.value == some (some 2)
#guard (result 2).answers.min.value == some (2,4)
#guard (result 2).answers.max.value == some (4,16)
#guard (result 1).answers.prove.value.isSome
#guard (result 2).answers.prove.value.isNone
#guard (match (result 2).answers.classify.value with | some .boundedMany => true | _ => false)

end PlaneExample

namespace RadicalExample

open Problema Problema.Standard

-- For a nonnegative n, collect the sign and the square of √n.
-- Keep the square of each rational answer as a second coordinate.
def input (n : Int) : Radicals.Input :=
  let t := Radical.Expr.surd (some 0) (some 1)
  ⟨some (Rat.ofInt n), [.sign t, .value (.power t 2)], some 1⟩
def decorate : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => x*x)
def result (n : Int) := decorate.solve (Radicals.run (input n))
example (n : Int) : Verified (decorate.design (Radicals.reference (input n))) (result n) :=
  (Radicals.composable.2 (input n) _ decorate).1

#guard (result (-1)).answers.one.value.isNone
#guard (result 0).answers.unique.value == some (0,0)
#guard (result 2).answers.all.value.isSome
#guard (result 2).answers.count.value == some (some 2)
#guard (result 2).answers.min.value == some (1,1)
#guard (result 2).answers.max.value == some (2,4)
#guard (result 0).answers.prove.value.isSome
#guard (result 2).answers.prove.value.isNone
#guard (match (result 2).answers.classify.value with | some .boundedMany => true | _ => false)

end RadicalExample

namespace SignChartExample
open Problema Problema.Standard

-- Endpoints attained by z(z-n)/(z+1)² ≤ 0 on [1,∞).
def bounds (n : Rat) : SignCharts.Input :=
  ⟨some (.ratio .le 1 [(0,1),(n,1)] [(-1,2)]),
    [(.edge false true,some (.cut .ge 1)),(.edge true true,some (.cut .ge 1))],some 1⟩
def square : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => x*x)
def result (n : Rat) := square.solve (SignCharts.run (bounds n))
example (n : Rat) : Verified (square.design (SignCharts.reference (bounds n))) (result n) :=
  (SignCharts.composable.2 (bounds n) _ square).1
#guard (result 0).answers.one.value.isNone
#guard (result 1).answers.unique.value == some (1,1)
#guard (result 3).answers.all.value.isSome
#guard (result 3).answers.count.value == some (some 2)
#guard (result 3).answers.min.value == some (1,1)
#guard (result 3).answers.max.value == some (3,9)
#guard (result 1).answers.prove.value.isSome
#guard (result 3).answers.prove.value.isNone
#guard (match (result 3).answers.classify.value with | some .boundedMany => true | _ => false)

end SignChartExample

namespace PiecewiseExample

open Problema Problema.Standard

-- Attach the signed displacement from the center to each root of 2|x-1| = n.
def distances (n : Int) : PiecewiseFunctions.Input :=
  ⟨some 0, some 0, [some (.absolute 2 1)], [(.roots, some (Rat.ofInt n))], some (3/2)⟩
def displace : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => x-1)
def result (n : Int) := displace.solve (PiecewiseFunctions.run (distances n))
example (n : Int) :
    Verified (displace.design (PiecewiseFunctions.reference (distances n))) (result n) :=
  (PiecewiseFunctions.composable.2 (distances n) _ displace).1

#guard (result (-1)).answers.one.value.isNone
#guard (result 0).answers.unique.value == some (1,0)
#guard (result 3).answers.all.value.isSome
#guard (result 3).answers.count.value == some (some 2)
#guard (result 3).answers.min.value == some (-1/2,-3/2)
#guard (result 3).answers.max.value == some (5/2,3/2)
#guard (result 0).answers.prove.value.isSome
#guard (result 3).answers.prove.value.isNone
#guard (match (result 3).answers.classify.value with | some .boundedMany => true | _ => false)

end PiecewiseExample

namespace TriangleExample
open Problema Problema.Standard

-- Attach the complementary squared component to each answer.
def angles (n : Rat) : Triangles.Input :=
  ⟨some ⟨(0,0),(n,0),(n,1)⟩,[⟨0,.spread⟩,⟨0,.cosinesquared⟩],some (1/2)⟩
def withComplement : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => 1-x)
def result (n : Rat) := withComplement.solve (Triangles.run (angles n))
example (n : Rat) :
    Verified (withComplement.design (Triangles.reference (angles n))) (result n) :=
  (Triangles.composable.2 (angles n) _ withComplement).1
#guard (result 0).answers.one.value.isNone
#guard (result 1).answers.unique.value == some (1/2,1/2)
#guard (result 2).answers.all.value.isSome
#guard (result 2).answers.count.value == some (some 2)
#guard (result 2).answers.min.value == some (1/5,4/5)
#guard (result 2).answers.max.value == some (4/5,1/5)
#guard (result 1).answers.prove.value.isSome
#guard (result 2).answers.prove.value.isNone
#guard (match (result 2).answers.classify.value with | some .boundedMany => true | _ => false)

end TriangleExample

namespace TrigIdentityExample
open Problema Problema.Standard

-- Compare cos(2x) with 1 − 2 sin²(x), then attach each result's denominator.
def sample (r : Rat) : TrigIdentities.Input :=
  ⟨1, some (.cos ⟨[2], by decide⟩),
    [.identity (some (.sub (.const 1) (.mul (.const r) (.pow (.sin ⟨[1], by decide⟩) 2)))),
     .evaluate [[some (3/5),some (4/5)]]], some 0⟩
def attach : Steps Rat (Nat × Rat) := .thenDo (.thenDo .start (.define Rat.den)) .swap
def result (r : Rat) := attach.solve (TrigIdentities.run (sample r))
example (r : Rat) : Verified (attach.design (TrigIdentities.reference (sample r))) (result r) :=
  (TrigIdentities.composable.2 (sample r) _ attach).1

#guard (result 2).answers.one.value == some (1,1)
#guard (result 2).answers.unique.value.isNone
#guard (result 2).answers.all.value.isSome
#guard (result 2).answers.count.value == some (some 2)
#guard (result 2).answers.min.value == some (25,-7/25)
#guard (result 2).answers.max.value == some (1,1)
#guard (result 2).answers.prove.value.isNone
#guard (match (result 2).answers.classify.value with | some .boundedMany => true | _ => false)
#guard (result 3).answers.prove.value.isSome

end TrigIdentityExample

namespace RotationExample

open Problema Problema.Standard

-- Record a sine zero in turns and degrees on [1/4,n/4].
def zeros (n : Int) : Rotations.Input :=
  ⟨Rotation.problem true true (some (1/4)) (some (Rat.ofInt n/4))
    (some ⟨⟨.sin,1,0⟩,⟨.sin,0,0⟩⟩) [],some (1/2)⟩

def degrees : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => 360*x)
def result (n : Int) := degrees.solve (Rotations.run (zeros n))
example (n : Int) : Verified (degrees.design (Rotations.reference (zeros n))) (result n) :=
  (Rotations.composable.2 (zeros n) _ degrees).1

#guard (result 1).answers.one.value.isNone
#guard (result 2).answers.unique.value == some (1/2,180)
#guard (result 4).answers.all.value.isSome
#guard (result 4).answers.count.value == some (some 2)
#guard (result 4).answers.min.value == some (1/2,180)
#guard (result 4).answers.max.value == some (1,360)
#guard (result 4).answers.prove.value.isNone
#guard (match (result 4).answers.classify.value with | some .boundedMany => true | _ => false)

end RotationExample

namespace FunctionLimitExample

open Problema Problema.Standard

-- At 1, (x²−1)/(n(x−1)) tends to 2/n for n ≠ 0.
-- Compare with a right branch of constant value 2 and attach the difference.
def sample (n : Rat) : FunctionLimits.Input :=
  let hole : FunctionLimit.Branch :=
    ⟨[some (-1),some 0,some 1],[some (-n),some n]⟩
  let two : FunctionLimit.Branch := ⟨[some 2],[some 1]⟩
  ⟨[⟨.both,some 1,.single hole⟩,⟨.right,some 1,.split hole two⟩],some 2⟩
def compare : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => x-2)
def result (n : Rat) := compare.solve (FunctionLimits.run (sample n))
example (n : Rat) : Verified (compare.design (FunctionLimits.reference (sample n))) (result n) :=
  (FunctionLimits.composable.2 (sample n) _ compare).1
#guard (result 0).answers.one.value == some (2,0)
#guard (result 1).answers.unique.value == some (2,0)
#guard (result 2).answers.all.value.isSome
#guard (result 2).answers.count.value == some (some 2)
#guard (result 2).answers.min.value == some (1,-1)
#guard (result 2).answers.max.value == some (2,0)
#guard (result 2).answers.prove.value.isSome
#guard (result (1/2)).answers.prove.value.isNone
#guard (match (result 2).answers.classify.value with | some .boundedMany => true | _ => false)

end FunctionLimitExample

namespace DerivativeExample
open Problema Problema.Standard

-- Attach the height of t³ − 3nt to each rational stationary point.
def cubic (n : Rat) : Derivatives.Input :=
  ⟨[some 0, some (-3*n), some 0, some 1], [.stationary], some 0⟩
def graph (n : Rat) : Steps Rat (Rat × Rat) :=
  .thenDo .start (.define fun x => x*x*x - 3*n*x)
def result (n : Rat) := (graph n).solve (Derivatives.run (cubic n))
example (n : Rat) : Verified ((graph n).design (Derivatives.reference (cubic n))) (result n) :=
  (Derivatives.composable.2 (cubic n) _ (graph n)).1

#guard (result (-1)).answers.one.value.isNone
#guard (result 0).answers.unique.value == some (0,0)
#guard (result 1).answers.all.value.isSome
#guard (result 1).answers.count.value == some (some 2)
#guard (result 1).answers.min.value == some (-1,2)
#guard (result 1).answers.max.value == some (1,-2)
#guard (result 0).answers.prove.value.isSome
#guard (result 1).answers.prove.value.isNone
#guard (match (result 1).answers.classify.value with | some .boundedMany => true | _ => false)

end DerivativeExample

namespace IntegralExample
open Problema Problema.Standard

-- Splitting at any rational point preserves the integral of x² on [0,1].
def splitAt (t : Rat) : Integrals.Input :=
  let area := fun a b => Integral.Query.interval (some a) (some b) [some 0,some 0,some 1]
  ⟨[area 0 1, .add (area 0 t) (area t 1)], some (1/3)⟩
def attach : Steps Rat (Nat × Rat) :=
  .thenDo (.thenDo .start (.define Rat.den)) .swap
def result (t : Rat) := attach.solve (Integrals.run (splitAt t))
example (t : Rat) : Verified (attach.design (Integrals.reference (splitAt t))) (result t) :=
  (Integrals.composable.2 (splitAt t) _ attach).1
#guard (result (-1/2)).answers.unique.value == some (3,1/3)
#guard (result (2/5)).answers.prove.value.isSome

end IntegralExample

namespace ConvergenceExample

open Problema Problema.Standard

-- Compare the limit of 1 + q^i with the sum of q^i. Record each result's excess over one.
def input (q : Rat) : ConvergentSeries.Input :=
  ⟨[Convergence.query .limit false [some ⟨1,1⟩,some ⟨1,q⟩] [],
    Convergence.query .series false [some ⟨1,q⟩] []], some 1⟩
def excess : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => x-1)
def result (q : Rat) := excess.solve (ConvergentSeries.run (input q))
example (q : Rat) : Verified (excess.design (ConvergentSeries.reference (input q))) (result q) :=
  (ConvergentSeries.composable.2 (input q) _ excess).1

#guard (result (-1)).answers.one.value.isNone
#guard (result 0).answers.unique.value == some (1,0)
#guard (result (1/2)).answers.all.value.isSome
#guard (result (1/2)).answers.count.value == some (some 2)
#guard (result (1/2)).answers.min.value == some (1,0)
#guard (result (1/2)).answers.max.value == some (2,1)
#guard (result 0).answers.prove.value.isSome
#guard (result (1/2)).answers.prove.value.isNone
#guard (match (result (1/2)).answers.classify.value with | some .boundedMany => true | _ => false)

end ConvergenceExample

namespace FiniteGroupExample

open Problema Problema.Standard

-- Label each element generated by n in the cyclic group of order four
-- with its image under the parity homomorphism.
def cyclic (n : Int) : Groups.Input :=
  ⟨4, (· + ·), [.generated (Group.elements [some (Rat.ofInt n)])], some 1⟩
def withParity : Steps Rat (Rat × Int) := .thenDo .start (.define fun x => x.num % 2)
def result (n : Int) := withParity.solve (Groups.run (cyclic n))
example (n : Int) :
    Verified (withParity.design (Groups.reference (cyclic n))) (result n) :=
  (Groups.composable.2 (cyclic n) _ withParity).1

#guard (result (-1)).answers.one.value.isNone
#guard (result 0).answers.unique.value == some (0,0)
#guard (result 2).answers.all.value.isSome
#guard (result 2).answers.count.value == some (some 2)
#guard (result 2).answers.min.value == some (0,0)
#guard (result 2).answers.max.value == some (2,0)
#guard (result 2).answers.prove.value.isNone
#guard (match (result 2).answers.classify.value with | some .boundedMany => true | _ => false)

end FiniteGroupExample

namespace RingExample
open Problema Problema.Standard

-- Attach the ordinary square to each least label solving x² = n over three elements.
def squares (n : Int) : Rings.Input :=
  ⟨3,⟨0,1,(· + ·),(· * ·)⟩,fun x => decide (x = 0),
    [.roots (.times .indeterminate .indeterminate) (.label (some (Rat.ofInt n)))],some 0⟩
def decorate : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => x*x)
def result (n : Int) := decorate.solve (Rings.run (squares n))
example (n : Int) : Verified (decorate.design (Rings.reference (squares n))) (result n) :=
  (Rings.composable.2 (squares n) _ decorate).1

#guard (result 2).answers.one.value.isNone
#guard (result 0).answers.unique.value == some (0,0)
#guard (result 1).answers.all.value.isSome
#guard (result 1).answers.count.value == some (some 2)
#guard (result 1).answers.min.value == some (1,1)
#guard (result 1).answers.max.value == some (2,4)
#guard (result 0).answers.prove.value.isSome
#guard (result 1).answers.prove.value.isNone
#guard (match (result 1).answers.classify.value with | some .boundedMany => true | _ => false)

end RingExample

namespace FieldExample
open Problema Problema.Standard

-- Attach the square of each label reported for 1/n and n/n in F₃.
def three : Field.Table 3 :=
  ⟨0,1,List.get [List.get [0,1,2],List.get [1,2,0],List.get [2,0,1]],
    List.get [List.get [0,0,0],List.get [0,1,2],List.get [0,2,1]]⟩
def input (n : Rat) : Fields.Input :=
  let x := Field.Expr.label (n := 3) (some n)
  ⟨3,three,[.value (.apply .div (.label (some 1)) x),.value (.apply .div x x)],some 1⟩
def square : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => x*x)
def result (n : Rat) := square.solve (Fields.run (input n))
example (n : Rat) : Verified (square.design (Fields.reference (input n))) (result n) :=
  (Fields.composable.2 (input n) _ square).1

#guard (result 0).answers.one.value.isNone
#guard (result 1).answers.unique.value == some (1,1)
#guard (result 2).answers.all.value.isSome
#guard (result 2).answers.count.value == some (some 2)
#guard (result 2).answers.min.value == some (1,1)
#guard (result 2).answers.max.value == some (2,4)
#guard (result 1).answers.prove.value.isSome
#guard (result 2).answers.prove.value.isNone
#guard (match (result 2).answers.classify.value with | some .boundedMany => true | _ => false)

end FieldExample

namespace ODEExample

open Problema Problema.Standard

-- With y″ = −2 and y(0) = y(n) = 0, record the square of each observation.
def input (n : Rat) : ODEs.Input :=
  ⟨[some (-2)], [ODE.ends (some 0) (some 0) (some n) (some 0)],
    [.jet 0 (some 2), .jet 1 (some 1)], some 0⟩
def square : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => x*x)
def result (n : Rat) := square.solve (ODEs.run (input n))
example (n : Rat) : Verified (square.design (ODEs.reference (input n))) (result n) :=
  (ODEs.composable.2 (input n) _ square).1

#guard (result 0).answers.one.value.isNone
#guard (result 2).answers.unique.value == some (0,0)
#guard (result 3).answers.all.value.isSome
#guard (result 3).answers.count.value == some (some 2)
#guard (result 3).answers.min.value == some (1,1)
#guard (result 3).answers.max.value == some (2,4)
#guard (result 2).answers.prove.value.isSome
#guard (result 3).answers.prove.value.isNone
#guard (match (result 3).answers.classify.value with | some .boundedMany => true | _ => false)

end ODEExample

namespace PDEExample
open Problema Problema.Standard

-- With speed 2t and source n, u(x,t) = n((x − t²)² + t).
-- Attach the squared magnitude to each observation at (3,1).
def experiment (n : Rat) : PDEs.Input :=
  ⟨[some 0,some 2], [some n], some 0, [some 0,some 0,some n],
   [(.value,some 3,some 1),(.partialx,some 3,some 1),(.partialt,some 3,some 1)], some 0⟩
def squared : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => x*x)
def result (n : Rat) := squared.solve (PDEs.run (experiment n))
example (n : Rat) : Verified (squared.design (PDEs.reference (experiment n))) (result n) :=
  (PDEs.composable.2 (experiment n) _ squared).1

#guard (result 2).answers.one.value.isSome
#guard (result 0).answers.unique.value == some (0,0)
#guard (result 2).answers.all.value.isSome
#guard (result 2).answers.count.value == some (some 3)
#guard (result 2).answers.min.value == some (-14,196)
#guard (result 2).answers.max.value == some (10,100)
#guard (result 0).answers.prove.value.isSome
#guard (result 2).answers.prove.value.isNone
#guard (match (result 2).answers.classify.value with | some .boundedMany => true | _ => false)

end PDEExample

namespace ContinuityExample
open Problema Problema.Standard

-- With 0 ≤ b < 1 both tests give 1. At b = 1 the pointwise limit jumps.
def sample (b : Rat) : Continuity.Input :=
  ⟨[some (.sequence false 0 b [1] [] none),
     some (.sequence true 0 b [1] [] none)],some 1⟩
def complement : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => 1-x)
def result (b : Rat) := complement.solve (Continuity.run (sample b))
example (b : Rat) : Verified (complement.design (Continuity.reference (sample b))) (result b) :=
  (Continuity.composable.2 (sample b) _ complement).1
#guard (result (-1)).answers.one.value.isNone
#guard (result (1/2)).answers.unique.value == some (1,0)
#guard (result 1).answers.all.value.isSome
#guard (result 1).answers.count.value == some (some 2)
#guard (result 1).answers.min.value == some (0,1)
#guard (result 1).answers.max.value == some (1,0)
#guard (result 1).answers.prove.value.isSome
#guard (match (result 1).answers.classify.value with | some .boundedMany => true | _ => false)

end ContinuityExample

namespace CompactnessExample

open Problema Problema.Standard

-- Record each missing limit or first uncovered point with its distance to 3.
def input (n : Rat) : Compactness.Input :=
  ⟨[some ⟨0,n⟩,some ⟨n,1⟩],[some .missing,some (.gaps [⟨0,3⟩])],some 0⟩
def distance : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => (x-3).abs)
def result (n : Rat) := distance.solve (Compactness.run (input n))
example (n : Rat) : Verified (distance.design (Compactness.reference (input n))) (result n) :=
  (Compactness.composable.2 (input n) _ distance).1

#guard (result 0).answers.one.value.isNone
#guard (result 1).answers.unique.value == some (0,3)
#guard (result 2).answers.all.value.isSome
#guard (result 2).answers.count.value == some (some 2)
#guard (result 2).answers.min.value == some (0,3)
#guard (result 2).answers.max.value == some (3,0)
#guard (result 1).answers.prove.value.isSome
#guard (result 2).answers.prove.value.isNone
#guard (match (result 2).answers.classify.value with | some .boundedMany => true | _ => false)

end CompactnessExample

namespace MeasureExample

open Problema Problema.Standard

-- On the atoms {0,1} and {2}, the two integrals are 2-n and 2+n.
def signed (n : Int) : Measures.Input :=
  ⟨3,[Topology.points [0,1]],[some 1,some 1,some (Rat.ofInt n)],
    [.integrate [some 1,some 1,some (-1)],.integrate [some 1,some 1,some 1]],some 2⟩
def withSquare : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => x * x)
def result (n : Int) := withSquare.solve (Measures.run (signed n))
example (n : Int) :
    Verified (withSquare.design (Measures.reference (signed n))) (result n) :=
  (Measures.composable.2 (signed n) _ withSquare).1
#guard (result (-1)).answers.one.value.isNone
#guard (result 0).answers.unique.value == some (2,4)
#guard (result 2).answers.all.value.isSome
#guard (result 2).answers.count.value == some (some 2)
#guard (result 2).answers.min.value == some (0,0)
#guard (result 2).answers.max.value == some (4,16)
#guard (result 2).answers.prove.value.isNone
#guard (match (result 2).answers.classify.value with | some .boundedMany => true | _ => false)

end MeasureExample

namespace InductionExample

open Problema Problema.Standard

-- A parameter controls the base case and the first step. The final
-- rule needs both intermediate conclusions. Record a label with each atom.
def guarded (k : Int) : Induction.Rules 4 :=
  [⟨3,[1,2],true⟩,⟨2,[1],true⟩,⟨1,[0],decide (0 < k)⟩,⟨0,[],decide (-1 < k)⟩]
def system (k : Int) : InductiveRules.Input := ⟨4,guarded k,[.members],some 1⟩
def label : Steps Rat (Rat × Rat) := .thenDo .start (.define fun x => x / 2)
def result (k : Int) := label.solve (InductiveRules.run (system k))
example (k : Int) :
    Verified (label.design (InductiveRules.reference (system k))) (result k) :=
  (InductiveRules.composable.2 (system k) _ label).1
#guard (result (-1)).answers.one.value.isNone
#guard (result 0).answers.unique.value == some (0,0)
#guard (result 1).answers.all.value.isSome
#guard (result 1).answers.count.value == some (some 4)
#guard (result 1).answers.min.value == some (0,0)
#guard (result 1).answers.max.value == some (3,3/2)
#guard (result 1).answers.prove.value.isNone
#guard (match (result 1).answers.classify.value with | some .boundedMany => true | _ => false)

-- Rule induction transports any derivation along an increase in the parameter.
example {k : Int} {x : Fin 4} (d : Induction.Generated (guarded k) x) :
    ∀ m : Int, k ≤ m → Induction.Generated (guarded m) x := by
  refine Induction.rule_induction (guarded k)
    (fun a m => k ≤ m → Induction.Generated (guarded m) a) ?_ d
  intro r hr active sub m h
  refine Induction.Generated.apply ⟨r.conclusion,r.premises,true⟩ ?_ rfl
    (fun a ha => (sub a ha).2 m h)
  simp only [guarded,List.mem_cons,List.not_mem_nil,or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl (by simp [Int.lt_of_lt_of_le (of_decide_eq_true active) h])))
  · exact .inr (.inr (.inr (by simp [Int.lt_of_lt_of_le (of_decide_eq_true active) h])))

end InductionExample

namespace ConjectureExample
open Problema Problema.Standard

-- Which hypotheses suffice for atom 4? Retain the mask and attach
-- a flag for whether atom 2 belongs to that minimal explanation.
def input (w : Rat) : Conjectures.Input :=
  ⟨5,[⟨some w,3,[0,1]⟩,⟨some 1,4,[3]⟩,⟨some (w-1),4,[2]⟩],
    [.explain [0,1,2] 4],some 3⟩

def decorate : Steps Rat (Rat × Bool) :=
  .thenDo .start (.define fun x => x.num.toNat.testBit 2)
def result (w : Rat) := decorate.solve (Conjectures.run (input w))
example (w : Rat) : Verified (decorate.design (Conjectures.reference (input w))) (result w) :=
  (Conjectures.composable.2 (input w) _ decorate).1

#guard (result 0).answers.one.value.isNone
#guard (result 1).answers.unique.value == some (3,false)
#guard (result 2).answers.all.value.isSome
#guard (result 2).answers.count.value == some (some 2)
#guard (result 2).answers.min.value == some (3,false)
#guard (result 2).answers.max.value == some (4,true)
#guard (result 1).answers.prove.value.isSome
#guard (result 2).answers.prove.value.isNone
#guard (match (result 2).answers.classify.value with | some .boundedMany => true | _ => false)

end ConjectureExample
