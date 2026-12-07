import Submission.E8TargetCharacter

namespace Submission.E8WeightOrbit

open LieModule
open Submission.E8Complex Submission.E8HighestWeight
open Submission.E8WeightCombinatorics Submission.E8WeightLabels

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

/-- The integral Dynkin label of an actual target weight. -/
def weightLabel (χ : Weight ℂ H M) : ZLabel :=
  fun i ↦ HighestWeight.integralCoordinate
    (M := M) E8HighestWeight.e8Basis χ (E8Complex.simpleEquiv i)

theorem weightOfLabel_weightLabel (χ : Weight ℂ H M) :
    weightOfLabel (weightLabel χ) = (χ : Module.Dual ℂ H) := by
  apply weight_ext
  intro i
  rw [dynkinValue_weightOfLabel]
  change
    ((HighestWeight.integralCoordinate
      (M := M) E8HighestWeight.e8Basis χ
        (E8Complex.simpleEquiv i) : ℤ) : ℂ) =
      χ (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i))
  exact HighestWeight.integralCoordinate_spec
    (M := M) E8HighestWeight.e8Basis χ (E8Complex.simpleEquiv i)

/-- One simple-reflection step on integral Dynkin labels. -/
def Step (l k : ZLabel) : Prop :=
  ∃ i : Fin 8, k = reflectLabel i l

/-- Reachability by a finite sequence of simple reflections. -/
abbrev Reachable (l k : ZLabel) : Prop :=
  Relation.ReflTransGen Step l k

theorem step_symmetric {l k : ZLabel} (h : Step l k) : Step k l := by
  obtain ⟨i, rfl⟩ := h
  refine ⟨i, ?_⟩
  exact (reflectLabel_involutive i l).symm

theorem reachable_symmetric {l k : ZLabel} (h : Reachable l k) :
    Reachable k l := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hxy hyz ih =>
      exact (Relation.ReflTransGen.head (step_symmetric hyz) ih)

/-- Simple reflection, regarded as an operation on the finite type of actual
target weights. -/
def reflectActualWeight (i : Fin 8) (χ : Weight ℂ H M) :
    Weight ℂ H M := by
  let ψ := Submission.Sl2Weyl.reflectWeight H
    (E8HighestWeight.e8Basis.baseSupp (E8Complex.simpleEquiv i))
    (χ : Module.Dual ℂ H)
    (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i))
  refine ⟨ψ, ?_⟩
  intro hbot
  have hreflect :
      Module.finrank ℂ (genWeightSpace M ψ) =
        Module.finrank ℂ
          (genWeightSpace M (χ : Module.Dual ℂ H)) :=
    Submission.Sl2Weyl.finrank_genWeightSpace_simple_reflect
      (M := M) E8HighestWeight.e8Basis
        (E8Complex.simpleEquiv i) (χ : Module.Dual ℂ H)
  have hleft : Module.finrank ℂ (genWeightSpace M ψ) = 0 := by
    change Module.finrank ℂ (genWeightSpace M ψ : Submodule ℂ M) = 0
    rw [Submodule.finrank_eq_zero]
    exact congrArg LieSubmodule.toSubmodule hbot
  have hright : Module.finrank ℂ
      (genWeightSpace M (χ : Module.Dual ℂ H)) ≠ 0 := by
    intro hzero
    apply χ.genWeightSpace_ne_bot
    apply (LieSubmodule.toSubmodule_inj _ _).mp
    rw [LieSubmodule.bot_toSubmodule]
    exact Submodule.finrank_eq_zero.mp hzero
  exact hright (hreflect.symm.trans hleft)

theorem weightLabel_reflectActualWeight (i : Fin 8)
    (χ : Weight ℂ H M) :
    weightLabel (reflectActualWeight i χ) =
      reflectLabel i (weightLabel χ) := by
  apply weightOfLabel_injective
  calc
    weightOfLabel (weightLabel (reflectActualWeight i χ)) =
        ((reflectActualWeight i χ : Weight ℂ H M) :
          Module.Dual ℂ H) :=
      weightOfLabel_weightLabel (reflectActualWeight i χ)
    _ = Submission.Sl2Weyl.reflectWeight H
        (E8HighestWeight.e8Basis.baseSupp (E8Complex.simpleEquiv i))
        (χ : Module.Dual ℂ H)
        (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i)) := rfl
    _ = Submission.Sl2Weyl.reflectWeight H
        (E8HighestWeight.e8Basis.baseSupp (E8Complex.simpleEquiv i))
        (weightOfLabel (weightLabel χ))
        (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i)) := by
      rw [weightOfLabel_weightLabel]
    _ = weightOfLabel (reflectLabel i (weightLabel χ)) :=
      reflectWeight_weightOfLabel i (weightLabel χ)

/-- Every actual target weight is Weyl-conjugate to a dominant actual target
weight.  The proof maximizes the checked integral height on its finite
simple-reflection orbit. -/
theorem exists_dominant_reachable (χ : Weight ℂ H M) :
    ∃ ψ : Weight ℂ H M,
      Reachable (weightLabel χ) (weightLabel ψ) ∧
        ∀ i, 0 ≤ weightLabel ψ i := by
  classical
  letI : Fintype (Weight ℂ H M) := Fintype.ofFinite _
  let orbit : Finset (Weight ℂ H M) :=
    Finset.univ.filter fun ψ ↦
      Reachable (weightLabel χ) (weightLabel ψ)
  have hχ : χ ∈ orbit := by
    simp [orbit, Relation.ReflTransGen.refl]
  obtain ⟨ψ, hψ, hmax⟩ :=
    Finset.exists_max_image orbit
      (fun ψ ↦ labelHeight (weightLabel ψ)) ⟨χ, hχ⟩
  refine ⟨ψ, (Finset.mem_filter.mp hψ).2, ?_⟩
  intro i
  by_contra hnonneg
  have hneg : weightLabel ψ i < 0 := by omega
  let ψ' := reflectActualWeight i ψ
  have hψ' : ψ' ∈ orbit := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact Relation.ReflTransGen.tail
      (Finset.mem_filter.mp hψ).2
      ⟨i, weightLabel_reflectActualWeight i ψ⟩
  have hle := hmax ψ' hψ'
  rw [weightLabel_reflectActualWeight, labelHeight_reflect] at hle
  omega

end

end Submission.E8WeightOrbit
