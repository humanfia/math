module

import Lean.Elab.Task
public import Lean.Elab.Tactic.Basic
import Lean.Elab.Tactic.Cbv
public meta import Lean.Meta.Tactic.Cbv.Main
public meta import Lean.Meta.Tactic.AuxLemma

public section

namespace Submission.Helpers

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open Lean.Meta.Tactic.Cbv

elab "big_cbv" : tactic => do
  let goal ← getMainGoal
  let target ← goal.getType
  let baselineMetaState ← getThe Lean.Meta.State
  let temporary ← mkFreshExprMVar target
  let temporaryGoal := temporary.mvarId!
  let coreContext ← readThe Lean.Core.Context
  let coreState ← getThe Lean.Core.State
  let metaContext ← readThe Lean.Meta.Context
  let metaState ← getThe Lean.Meta.State
  let computation : Lean.MetaM Name := do
    let remaining ← cbvGoal temporaryGoal
    unless remaining.isNone do
      throwError "`big_cbv` did not close the goal"
    let proof ← instantiateMVars temporary
    let lemmaName ← mkAuxLemma [] target proof
    modifyThe Lean.Meta.State fun _ => baselineMetaState
    pure lemmaName
  let task ← liftM <| IO.asTask
    (computation.toIO coreContext coreState metaContext metaState)
    (prio := .dedicated)
  let result := task.get
  let (lemmaName, nextCoreState, nextMetaState) ←
    match result with
    | .ok value => pure value
    | .error error => throwError "`big_cbv` worker failed: {error}"
  modifyThe Lean.Core.State fun _ => nextCoreState
  modifyThe Lean.Meta.State fun _ => nextMetaState
  goal.assign (mkConst lemmaName)
  replaceMainGoal []

elab "big_kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let target ← goal.getType
  let some (_, left, _) := target.eq?
    | throwError "`big_kernel_rfl` expects an equality"
  let coreContext ← readThe Lean.Core.Context
  let coreState ← getThe Lean.Core.State
  let metaContext ← readThe Lean.Meta.Context
  let metaState ← getThe Lean.Meta.State
  let computation : Lean.MetaM Name := do
    let proof ← mkEqRefl left
    let lemmaName ← mkAuxLemma [] target proof
    modifyThe Lean.Meta.State fun _ => metaState
    pure lemmaName
  let task ← liftM <| IO.asTask
    (computation.toIO coreContext coreState metaContext metaState)
    (prio := .dedicated)
  let result := task.get
  let (lemmaName, nextCoreState, nextMetaState) ←
    match result with
    | .ok value => pure value
    | .error error =>
        throwError "`big_kernel_rfl` worker failed: {error}"
  modifyThe Lean.Core.State fun _ => nextCoreState
  modifyThe Lean.Meta.State fun _ => nextMetaState
  goal.assign (mkConst lemmaName)
  replaceMainGoal []

end Submission.Helpers
