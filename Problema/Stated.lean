import Problema.Meaning
import Problema.Print
import Lean.Elab.Tactic.Basic
/-!
The last step from the displayed texts to the mathematics. A certificate names
its question by two literals, the JSON object and the English text. `Stated`
says that Lean's own readers find the same question in both of them, and that
the dictionary gives it the meaning about which the rest of the certificate speaks.
-/

namespace Problema

/-- Questions have no parameters, unless a family of questions gives them values. -/
instance (priority := low) : Parameters := ⟨[]⟩

/-- What a JSON text asks. -/
def Json.question (text : String) : Option Statement :=
  (Json.read text).bind Statement.ofJson

/-- What a JSON text means. -/
noncomputable def Json.meaning [Parameters] (text : String) : Option Reference :=
  (Json.question text).bind Problema.meaning

/-- What an English text means. -/
noncomputable def Wording.meaning [Parameters] (text : String) : Option Reference :=
  (Wording.read text).bind Problema.meaning

variable {X A : Type} {topic : Topic} {json english : String} {reference : Meaning X A}

/-- Both texts ask the same question, and `reference` is what it means. -/
def Stated (topic : Topic) (json english : String) (reference : Meaning X A) : Prop :=
  ∃ question : Statement,
    Json.question json = some question ∧
    Wording.read english = some question ∧
    topic.meaning question = some ⟨X, A, reference⟩

namespace Stated

theorem json_meaning [Parameters] (listed : topic ∈ dictionary)
    (h : Stated topic json english reference) : Json.meaning json = some ⟨X, A, reference⟩ := by
  obtain ⟨q, hj, -, hm⟩ := h
  rw [Json.meaning, hj]
  exact Topic.whole listed hm

theorem english_meaning [Parameters] (listed : topic ∈ dictionary)
    (h : Stated topic json english reference) :
    Wording.meaning english = some ⟨X, A, reference⟩ := by
  obtain ⟨q, -, he, hm⟩ := h
  rw [Wording.meaning, he]
  exact Topic.whole listed hm

/-- Both texts are what the writers print for the question, so the readers find it. -/
theorem intro (data : Data) (question : Statement)
    (json_text : json = String.ofList (Print.json false data []))
    (json_plain : Print.ascii data = true)
    (json_question : Statement.ofJson data = some question)
    (english_text : english = String.ofList (Print.statement question))
    (english_plain : Print.statementCheck question = true)
    (means : topic.meaning question = some ⟨X, A, reference⟩) :
    Stated topic json english reference :=
  ⟨question, by rw [Json.question, Print.read_json json_text json_plain]; exact json_question,
    Print.read_wording english_text english_plain, means⟩

/-- The same for texts with letters beyond ASCII. The kernel runs both readers,
which is slower but rare: names may use other scripts. -/
theorem read (question : Statement)
    (json_question : Json.question json = some question)
    (english_question : Wording.read english = some question)
    (means : topic.meaning question = some ⟨X, A, reference⟩) :
    Stated topic json english reference :=
  ⟨question, json_question, english_question, means⟩

end Stated

/-! ### The tactic `stated`

It runs both readers on the literals to find the question, and leaves every
equation to the kernel. If one of them is false, the kernel rejects the theorem. -/

open Lean Meta Elab Tactic

private def number (n : Nat) : Lean.Expr := mkRawNatLit n

private def integer : Int → Lean.Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (number n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (number n)

mutual
private def Data.expr : Data → Lean.Expr
  | .word w => mkApp (mkConst ``Data.word) (number w)
  | .int i => mkApp (mkConst ``Data.int) (integer i)
  | .bool b => mkApp (mkConst ``Data.bool) (toExpr b)
  | .list xs => mkApp (mkConst ``Data.list) (Items.expr xs)
  | .object fs => mkApp (mkConst ``Data.object) (Fields.expr fs)
private def Items.expr : Items → Lean.Expr
  | .nil => mkConst ``Items.nil
  | .cons x xs => mkApp2 (mkConst ``Items.cons) (Data.expr x) (Items.expr xs)
private def Fields.expr : Fields → Lean.Expr
  | .nil => mkConst ``Fields.nil
  | .cons n x fs => mkApp3 (mkConst ``Fields.cons) (number n) (Data.expr x) (Fields.expr fs)
end

private def Scope.expr : Scope → Lean.Expr
  | .integer => mkConst ``Scope.integer
  | .ratio => mkConst ``Scope.ratio
  | .observe o => mkApp (mkConst ``Scope.observe) o.expr
  | .result => mkConst ``Scope.result
  | .named ds => mkApp (mkConst ``Scope.named) ds.expr
  | .integers ns => mkApp (mkConst ``Scope.integers) ns.expr
  | .booleans ns => mkApp (mkConst ``Scope.booleans) ns.expr
  | .sets us vs => mkApp2 (mkConst ``Scope.sets) us.expr vs.expr

private def Request.expr : Request → Lean.Expr
  | .one => mkConst ``Request.one
  | .unique => mkConst ``Request.unique
  | .all => mkConst ``Request.all
  | .count => mkConst ``Request.count
  | .classify => mkConst ``Request.classify
  | .min c => mkApp (mkConst ``Request.min) c.expr
  | .max c => mkApp (mkConst ``Request.max) c.expr
  | .prove c => mkApp (mkConst ``Request.prove) c.expr

private def Statement.expr (q : Statement) : Lean.Expr :=
  mkApp3 (mkConst ``Statement.mk) q.scope.expr q.rule.expr q.request.expr

/-- Every letter of a text is ASCII. -/
private def plain (s : String) : Bool := s.all fun c => decide (c.toNat < 128)

/-- Proves `Stated topic "json" "english" reference`. -/
elab "stated" : tactic => liftMetaTactic fun goal => goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let (``Stated, #[X, A, topic, json, english, reference]) := target.getAppFnArgs
    | throwError "expected a goal of the form Stated topic json english reference"
  let .lit (.strVal j) := json | throwError "expected the JSON text"
  let .lit (.strVal e) := english | throwError "expected the English text"
  let some data := Json.read j | throwError "the JSON text is not in its canonical form"
  let some question := Wording.read e | throwError "the English text has no reading"
  let same (level : Nat) (type value : Lean.Expr) :=
    mkApp2 (mkConst ``Eq.refl [.ofNat level]) type value
  let some' (level : Nat) (type value : Lean.Expr) :=
    (mkApp (mkConst ``Option [.ofNat level]) type,
      mkApp2 (mkConst ``Option.some [.ofNat level]) type value)
  let (type, found) := some' 0 (mkConst ``Statement) question.expr
  let (type', meant) := some' 1 (mkConst ``Reference)
    (mkApp3 (mkConst ``Reference.mk) X A reference)
  let text (literal : Lean.Expr) := same 1 (mkConst ``String) literal
  let yes := same 1 (mkConst ``Bool) (toExpr true)
  if plain j && plain e then
    goal.assign <| mkAppN (mkConst ``Stated.intro)
      #[X, A, topic, json, english, reference, data.expr, question.expr,
        text json, yes, same 1 type found, text english, yes, same 2 type' meant]
  else
    goal.assign <| mkAppN (mkConst ``Stated.read)
      #[X, A, topic, json, english, reference, question.expr,
        same 1 type found, same 1 type found, same 2 type' meant]
  return []

end Problema
