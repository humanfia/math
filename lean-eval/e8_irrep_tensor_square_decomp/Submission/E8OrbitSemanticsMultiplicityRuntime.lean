import Submission.E8OrbitSemanticsCore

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

local instance targetComplementAddCommGroupMultiplicityRuntime :
    AddCommGroup M :=
  E8TargetWeights.targetComplementAddCommGroup

local instance targetComplementModuleMultiplicityRuntime : Module ℂ M :=
  E8TargetWeights.targetComplementModule

local instance targetComplementFiniteMultiplicityRuntime :
    FiniteDimensional ℂ M :=
  E8TargetWeights.targetComplementFinite

theorem orbitNodeMultiplicity_runtime (i : OrbitIndex) :
    E8FreudenthalFormula.multiplicity (M := M)
        (weightOfLabel orbitNodes[(i : Nat)]!.label.get) =
      nodeMultiplicity orbitNodes[(i : Nat)]! := by
  have hreach := orbitNode_reachable (i : Nat) i.isLt
  calc
    E8FreudenthalFormula.multiplicity (M := M)
        (weightOfLabel orbitNodes[(i : Nat)]!.label.get) =
        E8FreudenthalFormula.multiplicity (M := M)
          (weightOfLabel
            (seedLabel orbitNodes[(i : Nat)]!.seed).get) :=
      (multiplicity_eq_of_reachable hreach).symm
    _ = expectedMultiplicities
        (seedIndex orbitNodes[(i : Nat)]!.seed) :=
      seedMultiplicity orbitNodes[(i : Nat)]!.seed
    _ = nodeMultiplicity orbitNodes[(i : Nat)]! := rfl

end

end Submission.E8OrbitSemantics
