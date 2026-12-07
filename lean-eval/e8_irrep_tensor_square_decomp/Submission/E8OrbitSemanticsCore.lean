import Submission.E8OrbitSemanticsValid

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

local instance targetComplementAddCommGroupCore : AddCommGroup M :=
  E8TargetWeights.targetComplementAddCommGroup

local instance targetComplementModuleCore : Module ℂ M :=
  E8TargetWeights.targetComplementModule

local instance targetComplementFiniteCore : FiniteDimensional ℂ M :=
  E8TargetWeights.targetComplementFinite

private theorem orbitNode_reachable_of_valid
    (nodes : Array OrbitNode)
    (validFacts : ∀ (i : Nat), i < nodes.size →
      orbitMap.getD (packedKey nodes[i]!.label) nodes.size = i ∧
        match nodes[i]!.parent with
        | none => nodes[i]!.label = seedLabel nodes[i]!.seed
        | some (parent, j) =>
            parent < i ∧ parent < nodes.size ∧
              orbitMap.getD (packedKey nodes[parent]!.label)
                  nodes.size = parent ∧
              nodes[i]!.label = nodes[parent]!.label.reflect j ∧
              nodes[i]!.seed = nodes[parent]!.seed)
    (i : Nat) (hi : i < nodes.size) :
    Reachable (seedLabel nodes[i]!.seed).get
      nodes[i]!.label.get := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
      have hv := validFacts i hi
      cases hp : nodes[i]!.parent with
      | none =>
          rw [hp] at hv
          rw [hv.2]
      | some p =>
          rcases p with ⟨parent, j⟩
          rw [hp] at hv
          obtain ⟨hparent, hparentSize, _, hlabel, hseed⟩ := hv.2
          rw [hseed, hlabel, PackedLabel.get_reflect]
          exact Relation.ReflTransGen.tail
            (ih parent hparent hparentSize)
            ⟨j, rfl⟩

theorem orbitNode_reachable (i : Nat) (hi : i < orbitNodes.size) :
    Reachable (seedLabel orbitNodes[i]!.seed).get
      orbitNodes[i]!.label.get :=
  orbitNode_reachable_of_valid orbitNodes validIndex_facts i hi

end

end Submission.E8OrbitSemantics
