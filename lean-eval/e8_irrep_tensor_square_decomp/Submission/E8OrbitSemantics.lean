import Submission.E8OrbitSemanticsBijection
import Submission.E8OrbitRuntimeSum

namespace Submission.E8OrbitSemantics

open LieModule
open Submission.E8Complex Submission.E8HighestWeight
open Submission.E8WeightCombinatorics Submission.E8OrbitData
open Submission.E8WeightOrbit

noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 200000

local instance targetComplementAddCommGroupFinal : AddCommGroup M :=
  E8TargetWeights.targetComplementAddCommGroup

local instance targetComplementModuleFinal : Module ℂ M :=
  E8TargetWeights.targetComplementModule

local instance targetComplementFiniteFinal : FiniteDimensional ℂ M :=
  E8TargetWeights.targetComplementFinite

theorem target_finrank :
    Module.finrank ℂ M = 779247 := by
  calc
    Module.finrank ℂ M =
        ∑ χ : Weight ℂ H M,
          FormalCharacter.weightMultiplicity
            (M := M) E8HighestWeight.e8Basis χ :=
      FormalCharacter.finrank_eq_sum_weightMultiplicity
        (M := M) E8HighestWeight.e8Basis
    _ = ∑ i : OrbitIndex,
        FormalCharacter.weightMultiplicity
          (M := M) E8HighestWeight.e8Basis (orbitWeightEquiv i) :=
      (orbitWeightEquiv.sum_comp
        (fun χ : Weight ℂ H M =>
          FormalCharacter.weightMultiplicity
            (M := M) E8HighestWeight.e8Basis χ)).symm
    _ = ∑ i : OrbitIndex,
        nodeMultiplicity orbitNodes[(i : Nat)]! := by
      apply Finset.sum_congr rfl
      intro i _
      change E8FreudenthalFormula.multiplicity (M := M)
          ((orbitWeightEquiv i : Weight ℂ H M) :
            Module.Dual ℂ H) =
        nodeMultiplicity orbitNodes[(i : Nat)]!
      exact orbitNodeMultiplicity_runtime i
    _ = 779247 := E8OrbitCertificate.orbit_sum_runtime

end

end Submission.E8OrbitSemantics
