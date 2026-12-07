import Submission.E8OrbitSemanticsClosed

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

local instance targetComplementAddCommGroupBijection : AddCommGroup M :=
  E8TargetWeights.targetComplementAddCommGroup

local instance targetComplementModuleBijection : Module ℂ M :=
  E8TargetWeights.targetComplementModule

local instance targetComplementFiniteBijection : FiniteDimensional ℂ M :=
  E8TargetWeights.targetComplementFinite

theorem orbitNodeLabel_injective :
    Function.Injective fun i : OrbitIndex =>
      orbitNodes[(i : Nat)]!.label := by
  intro i j hij
  apply Fin.ext
  change orbitNodes[(i : Nat)]!.label =
    orbitNodes[(j : Nat)]!.label at hij
  have hi := (validIndex_facts (i : Nat) i.isLt).1
  have hj := (validIndex_facts (j : Nat) j.isLt).1
  calc
    (i : Nat) =
        orbitMap.getD
          (packedKey orbitNodes[(i : Nat)]!.label)
          orbitNodes.size := hi.symm
    _ = orbitMap.getD
        (packedKey orbitNodes[(j : Nat)]!.label)
        orbitNodes.size := by rw [hij]
    _ = (j : Nat) := hj

theorem orbitWeight_injective : Function.Injective orbitWeight := by
  intro i j hij
  apply orbitNodeLabel_injective
  have hget :
      orbitNodes[(i : Nat)]!.label.get =
      orbitNodes[(j : Nat)]!.label.get := by
    apply weightOfLabel_injective
    exact congrArg (fun χ : Weight ℂ H M =>
      (χ : Module.Dual ℂ H)) hij
  have hpacked := congrArg PackedLabel.ofLabel hget
  simpa using hpacked

theorem orbitWeight_surjective : Function.Surjective orbitWeight := by
  intro χ
  obtain ⟨s, hs⟩ := actual_weight_reachable_from_seed χ
  obtain ⟨i, hi⟩ := reachable_has_node s hs
  refine ⟨i, ?_⟩
  apply Weight.ext
  intro x
  change weightOfLabel orbitNodes[(i : Nat)]!.label.get x = χ x
  rw [hi, weightOfLabel_weightLabel]
  rfl

noncomputable def orbitWeightEquiv : OrbitIndex ≃ Weight ℂ H M :=
  Equiv.ofBijective orbitWeight
    ⟨orbitWeight_injective, orbitWeight_surjective⟩

end

end Submission.E8OrbitSemantics
