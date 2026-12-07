import Submission.E8OrbitSemanticsMultiplicityRuntime

namespace Submission.E8OrbitSemantics

open LieModule
open Submission.E8Complex Submission.E8HighestWeight
open Submission.E8WeightCombinatorics Submission.E8WeightLabels
open Submission.E8WeylReduce Submission.E8OrbitData
open Submission.E8WeightOrbit

noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 200000

local instance targetComplementAddCommGroupMultiplicity : AddCommGroup M :=
  E8TargetWeights.targetComplementAddCommGroup

local instance targetComplementModuleMultiplicity : Module ℂ M :=
  E8TargetWeights.targetComplementModule

local instance targetComplementFiniteMultiplicity : FiniteDimensional ℂ M :=
  E8TargetWeights.targetComplementFinite

private theorem expectedMultiplicities_seedIndex_ne_zero (s : Fin 7) :
    expectedMultiplicities (seedIndex s) ≠ 0 := by
  fin_cases s <;> decide

theorem orbitNodeMultiplicity_ne_zero (i : OrbitIndex) :
    E8FreudenthalFormula.multiplicity (M := M)
        (weightOfLabel orbitNodes[(i : Nat)]!.label.get) ≠ 0 := by
  rw [orbitNodeMultiplicity_runtime]
  exact expectedMultiplicities_seedIndex_ne_zero
    orbitNodes[(i : Nat)]!.seed

/-- The actual target weight represented by an orbit node. -/
def orbitWeight (i : OrbitIndex) : Weight ℂ H M :=
  ⟨weightOfLabel orbitNodes[(i : Nat)]!.label.get, by
    intro hbot
    apply orbitNodeMultiplicity_ne_zero i
    unfold E8FreudenthalFormula.multiplicity
    apply Submodule.finrank_eq_zero.mpr
    simpa only [LieSubmodule.bot_toSubmodule] using
      congrArg LieSubmodule.toSubmodule hbot⟩

theorem orbitWeight_label (i : OrbitIndex) :
    weightLabel (orbitWeight i) =
      orbitNodes[(i : Nat)]!.label.get := by
  apply weightOfLabel_injective
  rw [weightOfLabel_weightLabel]
  rfl

end

end Submission.E8OrbitSemantics
