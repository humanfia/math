/-
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Baptiste Tristan
-/

import SampCert.Extractor.Export
import SampCert.Extractor.Align
import SampCert.Samplers.Uniform.Code
import SampCert.Samplers.Bernoulli.Code
import SampCert.Samplers.BernoulliNegativeExponential.Code
import SampCert.Samplers.Laplace.Code
import SampCert.Samplers.Gaussian.Code

open SLang

/-! Extractor

Attributes which trigger extraction.

The names in this file are protected: the extractor will not work if these names are changed.a

Additionally, the following names are protected:
 - ``UniformPowerOfTwoSample``
-/

open Lean Lean.Meta Lean.ToDafny in
private def exportNormalized (declName : Name) (value : Expr) : MetaM Unit := do
  let info ← getConstInfo declName
  let (ins, out) ← toDafnyTypTop [] info.type
  let (args, body) ← toDafnyExprTop declName.toString ins.length [] value
  saveMethod (← CodeGen (MDef.mk declName.toString ins out args body))

private noncomputable def extractionGenLoop (iter : Nat) : SLang Bool := do
  if iter = 0 then return true
  else
    let B ← BernoulliExpNegSampleUnit 1 1 (by decide)
    if ¬ B = true then return B
    else
      BernoulliExpNegSampleGenLoop (iter - 1) >>= fun result => pure result

private noncomputable def extractionBoolBind (m : SLang Bool) : SLang Bool :=
  m >>= fun result => pure result

private noncomputable def extractionIntBind (m : SLang Int) : SLang Int :=
  m >>= fun result => pure result

private def extractionSucc (n : Nat) : Nat := n + 1

attribute [export_dafny] UniformSample
attribute [export_dafny] BernoulliSample
attribute [export_dafny] BernoulliExpNegSampleUnitLoop
attribute [export_dafny] BernoulliExpNegSampleUnitAux
attribute [export_dafny] BernoulliExpNegSampleUnit
open Lean in
run_meta do
  exportNormalized ``SLang.BernoulliExpNegSampleGenLoop (← getConstInfo ``extractionGenLoop).value!
open Lean in
run_meta do
  let value := (← getConstInfo ``SLang.BernoulliExpNegSample).value!
  let bindBody := (← getConstInfo ``extractionBoolBind).value!
  exportNormalized ``SLang.BernoulliExpNegSample (value.replace fun e =>
    if e.isAppOfArity ``SLang.BernoulliExpNegSampleUnit 3 then
      some (mkApp bindBody e).headBeta
    else none)
attribute [export_dafny] DiscreteLaplaceSampleLoopIn1Aux
attribute [export_dafny] DiscreteLaplaceSampleLoopIn1
attribute [export_dafny] DiscreteLaplaceSampleLoopIn2Aux
attribute [export_dafny] DiscreteLaplaceSampleLoopIn2
attribute [export_dafny] DiscreteLaplaceSampleLoop
attribute [export_dafny] DiscreteLaplaceSampleLoop'
attribute [export_dafny] DiscreteLaplaceSample
attribute [export_dafny] DiscreteLaplaceSampleOptimized
open Lean in
run_meta do
  let value := (← getConstInfo ``SLang.DiscreteLaplaceSampleMixed).value!
  let bindBody := (← getConstInfo ``extractionIntBind).value!
  exportNormalized ``SLang.DiscreteLaplaceSampleMixed (value.replace fun e =>
    if e.isAppOfArity ``SLang.DiscreteLaplaceSample 2 ||
       e.isAppOfArity ``SLang.DiscreteLaplaceSampleOptimized 2 then
      some (mkApp bindBody e).headBeta
    else none)
attribute [export_dafny] DiscreteGaussianSampleLoop
open Lean in
run_meta do
  let value := (← getConstInfo ``SLang.DiscreteGaussianSample).value!
  let succBody := (← getConstInfo ``extractionSucc).value!
  exportNormalized ``SLang.DiscreteGaussianSample (value.replace fun e =>
    if e.isAppOfArity ``Nat.succPNat 1 then
      some (mkApp succBody e.appArg!).headBeta
    else none)
