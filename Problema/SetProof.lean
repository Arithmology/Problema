import Lean.Elab.Tactic.Basic
/- Elaboration of a large equality between a circuit and a grid predicate
   can expand shared subterms many times. Ask the kernel about the fully
   applied equality directly. The resulting term is ordinary Eq.refl.
   Lean checks it again in the declaration, and Nanoda checks its export. -/
open Lean Elab Tactic in
elab "set_rfl" : tactic => liftMetaTactic fun goal => goal.withContext do
  let some (_, lhs, rhs) := (← instantiateMVars (← goal.getType)).eq? |
    throwError "expected equality"
  if lhs.hasMVar || rhs.hasMVar then throwError "expected fully specified set expressions"
  unless Kernel.isDefEqGuarded (← getEnv) (← getLCtx) lhs rhs do
    throwError "unequal set expressions"
  goal.assign (← Meta.mkEqRefl lhs)
  return []
