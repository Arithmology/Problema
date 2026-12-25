import Problema.Reading
import Problema.Probability
import Problema.Moments
import Problema.Regression
import Problema.LeastSquares
import Problema.Estimation
import Problema.Inference
import Problema.Distribution
/-!
The dictionary for probability and statistics.
-/

noncomputable section
namespace Problema.Reading
variable [Parameters]

/-! ### Probabilities on a finite sample space -/

/-- An event as a condition on the number of an outcome. -/
def event : Data → Option Probability.Event
  | e!["event" | ids] => do let ids ← each nat ids; some fun i => decide (i ∈ ids)
  | e!["full"] => some fun _ => true
  | e!["complement", a] => do let a ← event a; some fun i => !(a i)
  | e!["union", a, b] => do let a ← event a; let b ← event b; some fun i => a i || b i
  | e!["intersection", a, b] => do let a ← event a; let b ← event b; some fun i => a i && b i
  | e!["difference", a, b] => do let a ← event a; let b ← event b; some fun i => a i && !(b i)
  | _ => none
termination_by structural d => d

/-- The last event is the condition. Without one, every outcome counts. -/
def probabilitiesQuery : Data → Option Probability.Query
  | e!["chance", a] => do some (.chance (← event a) fun _ => true)
  | e!["chance", a, c] => do some (.chance (← event a) (← event c))
  | e!["independent", a, b] => do some (.independent (← event a) (← event b) fun _ => true)
  | e!["independent", a, b, c] => do some (.independent (← event a) (← event b) (← event c))
  | _ => none

def probabilities : Items → Option Values
  | i![w | qs] => do
    some (Probability.reading (← column w!"weights" w) (← each probabilitiesQuery qs))
  | _ => none

/-! ### Moments and regression -/

def momentsQuery : Data → Option Moment.Query
  | e!["expectation", x] => do some (.expectation (← column w!"values" x))
  | e!["variance", x] => do some (.variance (← column w!"values" x))
  | e!["covariance", x, y] => do
    some (.covariance (← column w!"values" x) (← column w!"values" y))
  | _ => none

def moments : Items → Option Values
  | i![w | qs] => do some (Moment.reading (← column w!"weights" w) (← each momentsQuery qs))
  | _ => none

def regressionQuery : Data → Option Regression.Query
  | e!["slope"] => some .slope
  | e!["intercept"] => some .intercept
  | e!["predict", x] => do some (.predict (← fraction x))
  | e!["residual", x, y] => do some (.residual (← fraction x) (← fraction y))
  | e!["mse"] => some .mse
  | e!["rss"] => some .rss
  | e!["rsquared"] => some .rsquared
  | _ => none

/-- The values of a point, then the observed value. -/
def pointAndValue : Items → Option (List (Option Rat) × Option Rat)
  | .cons v .nil => do some ([], ← fraction v)
  | .cons t rest => do
    let (ts, v) ← pointAndValue rest
    some ((← fraction t) :: ts, v)
  | .nil => none

/-- A query about a fit on several predictors. Coefficient zero is the intercept. -/
def designQuery : Data → Option LeastSquares.Query
  | e!["intercept"] => some (.coefficient 0)
  | e!["coefficient", j] => do some (.coefficient (← nat j))
  | e!["predict" | ts] => do some (.predict (← each fraction ts))
  | e!["residual" | ts] => do let (ts, v) ← pointAndValue ts; some (.residual ts v)
  | e!["mse"] => some .mse
  | e!["rss"] => some .rss
  | e!["rsquared"] => some .rsquared
  | _ => none

def regression : Items → Option Values
  | i![w, e!["predictors" | xs], y | qs] => do
    some (LeastSquares.reading (← column w!"weights" w) (← each (column w!"values") xs)
      (← column w!"values" y) (← each designQuery qs))
  | i![w, x, y | qs] => do
    some (Regression.reading (← column w!"weights" w) (← column w!"values" x)
      (← column w!"values" y) (← each regressionQuery qs))
  | _ => none

/-! ### Exact sampling distributions -/

/-- `average(n, d)` and its relatives combine n independent draws from d. -/
def design : Data → Option Estimation.Design
  | e!["sample", w, x] => do some (.sample (← column w!"weights" w) (← column w!"values" x))
  | e!["point", t] => do some (.sample [some 1] [← fraction t])
  | e!["add", a, b] => do some (.join (fun x y => x + y) (← design a) (← design b))
  | e!["sub", a, b] => do some (.join (fun x y => x - y) (← design a) (← design b))
  | e!["mul", a, b] => do some (.join (fun x y => x * y) (← design a) (← design b))
  | e!["min", a, b] => do some (.join (fun x y => min x y) (← design a) (← design b))
  | e!["max", a, b] => do some (.join (fun x y => max x y) (← design a) (← design b))
  | e!["minimum", n, a] => do some (.extreme true (← nat n) (← design a))
  | e!["maximum", n, a] => do some (.extreme false (← nat n) (← design a))
  | e!["sum", n, a] => do some (.draws (fun x y => x + y) (← nat n) (← design a))
  | e!["product", n, a] => do some (.draws (fun x y => x * y) (← nat n) (← design a))
  | e!["average", n, a] => do
    let n ← nat n
    some (.map (fun x => x / (n : Rat)) (.draws (fun x y => x + y) n (← design a)))
  | _ => none
termination_by structural d => d

def estimationQuery : Data → Option Estimation.Query
  | e!["support"] => some .support
  | e!["expectation"] => some .expectation
  | e!["variance"] => some .variance
  | e!["mass", t] => do some (.mass (← fraction t))
  | e!["cdf", t] => do some (.cdf (← fraction t))
  | e!["bias", t] => do some (.bias (← fraction t))
  | e!["mse", t] => do some (.mse (← fraction t))
  | e!["mae", t] => do some (.mae (← fraction t))
  | _ => none

def estimation : Items → Option Values
  | i![d | qs] => do some (Estimation.reading (← design d) (← each estimationQuery qs))
  | _ => none

/-! ### Exact tests and confidence sets -/

/-- How far a result x speaks against the model with the label t. -/
def score : Data → Option Inference.Score
  | e!["upper"] => some fun _ x => x
  | e!["lower"] => some fun _ x => -x
  | e!["twosided"] => some fun t x => Rat.abs (x - t)
  | _ => none

/-- A model: its label and a sample, or a sum or an average of draws from a sample. -/
def law : Data → Option Inference.Model
  | e!["law", t, e!["sample", w, x]] => do
    some ⟨← fraction t, ← design e!["sample", w, x]⟩
  | e!["law", t, e!["sum", n, e!["sample", w, x]]] => do
    some ⟨← fraction t, ← design e!["sum", n, e!["sample", w, x]]⟩
  | e!["law", t, e!["average", n, e!["sample", w, x]]] => do
    some ⟨← fraction t, ← design e!["average", n, e!["sample", w, x]]⟩
  | _ => none

def inferenceQuery (m : Nat) : Data → Option Inference.Query
  | e!["pvalue", i, z] => do some (.pvalue (← below m i) (← fraction z))
  | e!["reject", i, z] => do some (.reject (← below m i) (← fraction z))
  | e!["size", i] => do some (.size (← below m i))
  | e!["power", i, j] => do some (.power (← below m i) (← below m j))
  | e!["beta", i, j] => do some (.beta (← below m i) (← below m j))
  | e!["confidence", z] => do some (.confidence (← fraction z))
  | e!["interval", z] => do some (.interval (← fraction z))
  | _ => none

def inference : Items → Option Values
  | i![s, level, e!["models" | ms] | qs] => do
    some (Inference.reading (← score s) (← fraction level) (← each law ms)
      (← each (inferenceQuery ms.length) qs))
  | _ => none

/-! ### Mixtures of points and uniform intervals -/

def component : Data → Option Distribution.Component
  | e!["atom", w, t] => do some (.atom (← fraction w) (← fraction t))
  | e!["uniform", w, a, b] => do some (.uniform (← fraction w) (← fraction a) (← fraction b))
  | _ => none

/-- The two flags of an interval say whether its left and right ends belong to it. -/
def distributionQuery : Data → Option Distribution.Query
  | e!["below", x] => do some (.below (← fraction x))
  | e!["cdf", x] => do some (.cdf (← fraction x))
  | e!["mass", x] => do some (.mass (← fraction x))
  | e!["quantile", p] => do some (.quantile (← fraction p))
  | e!["open", a, b] => do some (.interval false false (← fraction a) (← fraction b))
  | e!["closed", a, b] => do some (.interval true true (← fraction a) (← fraction b))
  | e!["leftclosed", a, b] => do some (.interval true false (← fraction a) (← fraction b))
  | e!["rightclosed", a, b] => do some (.interval false true (← fraction a) (← fraction b))
  | _ => none

def distribution : Items → Option Values
  | i![e!["mixture" | cs] | qs] => do
    some (Distribution.reading (← each component cs) (← each distributionQuery qs))
  | _ => none

end Problema.Reading
