import Submission.E8OrbitData
import Submission.E8WeightOrbit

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

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan
abbrev M := E8TargetWeights.M

local instance targetComplementAddCommGroup : AddCommGroup M :=
  E8TargetWeights.targetComplementAddCommGroup

local instance targetComplementModule : Module ℂ M :=
  E8TargetWeights.targetComplementModule

local instance targetComplementFinite : FiniteDimensional ℂ M :=
  E8TargetWeights.targetComplementFinite

theorem targetMultiplicity_ambient (n : Fin 10) :
    E8FreudenthalFormula.multiplicity (M := M)
        (weightOfLabel (ambientLabel n)) =
      expectedMultiplicities n := by
  change E8TargetCharacter.multiplicities n = expectedMultiplicities n
  rw [E8TargetCharacter.multiplicities_eq_expected]

theorem exists_seedIndex_of_expected_ne_zero (n : Fin 10)
    (hn : expectedMultiplicities n ≠ 0) :
    ∃ s : Fin 7, seedIndex s = n := by
  fin_cases n
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · simp [expectedMultiplicities] at hn
  · exact ⟨3, rfl⟩
  · simp [expectedMultiplicities] at hn
  · simp [expectedMultiplicities] at hn
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩

theorem seedMultiplicity (s : Fin 7) :
    E8FreudenthalFormula.multiplicity (M := M)
        (weightOfLabel (seedLabel s).get) =
      expectedMultiplicities (seedIndex s) := by
  rw [seedLabel, PackedLabel.get_ofLabel]
  exact targetMultiplicity_ambient (seedIndex s)

theorem multiplicity_eq_of_reachable {l k : ZLabel}
    (h : Reachable l k) :
    E8FreudenthalFormula.multiplicity (M := M) (weightOfLabel l) =
      E8FreudenthalFormula.multiplicity (M := M) (weightOfLabel k) := by
  induction h with
  | refl => rfl
  | tail hxy hyz ih =>
      obtain ⟨i, rfl⟩ := hyz
      exact ih.trans
        (multiplicity_reflectLabel (M := M) i _).symm

theorem actual_weight_reachable_from_seed (χ : Weight ℂ H M) :
    ∃ s : Fin 7, Reachable (seedLabel s).get (weightLabel χ) := by
  obtain ⟨ψ, hχψ, hdom⟩ := exists_dominant_reachable χ
  have hmult : E8FreudenthalFormula.multiplicity (M := M)
      (weightOfLabel (weightLabel ψ)) ≠ 0 := by
    rw [weightOfLabel_weightLabel]
    unfold E8FreudenthalFormula.multiplicity
    intro hzero
    apply ψ.genWeightSpace_ne_bot
    apply (LieSubmodule.toSubmodule_inj _ _).mp
    rw [LieSubmodule.bot_toSubmodule]
    exact Submodule.finrank_eq_zero.mp hzero
  obtain ⟨n, hn⟩ :=
    E8WeylReduce.exists_ambientLabel_of_dominant_multiplicity_ne_zero
      (weightLabel ψ) hdom hmult
  have hnz : expectedMultiplicities n ≠ 0 := by
    rw [← targetMultiplicity_ambient n, ← hn]
    exact hmult
  obtain ⟨s, hs⟩ := exists_seedIndex_of_expected_ne_zero n hnz
  refine ⟨s, ?_⟩
  apply Relation.ReflTransGen.trans
    (show Reachable (seedLabel s).get (weightLabel ψ) by
      rw [seedLabel, PackedLabel.get_ofLabel, hs, hn])
  exact reachable_symmetric hχψ

end

end Submission.E8OrbitSemantics
