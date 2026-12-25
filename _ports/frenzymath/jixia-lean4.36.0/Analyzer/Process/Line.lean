/-
Copyright (c) 2024 BICMR@PKU. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Tony Beta Lambda
-/
import Lean
import Analyzer.Types
import Analyzer.Goal

open Lean Elab Meta Command

namespace Analyzer.Process.Line

private def goalsFromTacticInfo (useAfter : Bool) (ctxInfo : ContextInfo) (tacticInfo : TacticInfo) : IO (Array Goal) := do
  let (goals, mctx) :=
    if useAfter then (tacticInfo.goalsAfter, tacticInfo.mctxAfter)
    else (tacticInfo.goalsBefore, tacticInfo.mctxBefore)
  let ctxInfo := { ctxInfo with mctx := mctx }
  let results ← goals.mapM fun goal => do
    let lctx := (mctx.decls.find! goal).2
    ctxInfo.runMetaM lctx <|
      Meta.withLocalInstances (lctx.decls.toList.filterMap id) <|
        Goal.fromMVar goal
  return results.toArray

-- see Lean.Server.FileWorker.getInteractiveTermGoal
def getGoalsAt (infoTree : InfoTree) (fileMap : FileMap) (pos : String.Pos.Raw) : IO (Array Goal) :=
  let goals := infoTree.goalsAt? fileMap pos
  goals.toArray.flatMapM fun r => goalsFromTacticInfo r.useAfter r.ctxInfo r.tacticInfo

def onLoad : CommandElabM Unit :=
  enableInfoTree

def getResult : CommandElabM (Array LineInfo) := do
  let fileMap ← getFileMap
  let trees := (← getInfoTrees).toArray
  fileMap.positions.mapM fun p => do
    return {
      start := p,
      state := ← trees.flatMapM fun tree => getGoalsAt tree fileMap p
    }

end Analyzer.Process.Line
