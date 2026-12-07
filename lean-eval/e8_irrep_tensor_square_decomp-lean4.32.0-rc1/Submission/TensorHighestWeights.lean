import Submission.HighestContraction
import Submission.TensorDominant
import Submission.TensorCasimirData

namespace Submission.TensorHighestWeights

open LieModule Module
open Submission.E8Complex Submission.E8HighestWeight
open Submission.E8WeightCombinatorics Submission.E8WeightLabels
open Submission.HighestWeightCyclic
open Submission.HighestContraction Submission.TensorDominant
open scoped TensorProduct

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

local instance (priority := 20000) targetAmbientNormed :
    NormedAddCommGroup AdjointHighestWeight.TargetAmbient :=
  UnitaryTarget.targetAmbientMetricNormedAddCommGroup

local instance (priority := 20000) targetAmbientInner :
    InnerProductSpace ℂ AdjointHighestWeight.TargetAmbient :=
  UnitaryTarget.targetAmbientMetricInnerProductSpace

local instance targetCyclicInner :
    InnerProductSpace ℂ UnitaryTarget.TargetCyclic :=
  UnitaryTarget.targetCyclicInner

local instance targetComplementInner : InnerProductSpace ℂ M :=
  UnitaryTarget.targetComplementInner

abbrev T := M ⊗[ℂ] M

local instance targetTensorNormed : NormedAddCommGroup T :=
  TensorProduct.instNormedAddCommGroup

local instance targetTensorInnerProduct : InnerProductSpace ℂ T :=
  TensorProduct.instInnerProductSpace

def candidateWeight (i : Fin 40) : Module.Dual ℂ H :=
  weightOfLabel fun j => (TensorDominant.label i j : Int)

theorem candidateWeight_eq_dataWeight (i : Fin 40) :
    candidateWeight i = TensorCasimirData.weight i := by
  fin_cases i <;>
    apply weight_ext <;>
    intro j <;>
    fin_cases j <;>
    rfl

theorem candidateWeight_injective :
    Function.Injective candidateWeight := by
  intro i j hij
  apply TensorDominant.label_injective
  funext k
  have hk := congrArg (fun χ : Module.Dual ℂ H => dynkinValue χ k) hij
  simp only [candidateWeight, dynkinValue_weightOfLabel] at hk
  exact_mod_cast hk

theorem targetHighest_dynkin (i : Fin 8) :
    HighestContraction.highestWeight
        (E8HighestWeight.e8Basis.h'
          (E8Complex.simpleEquiv i)) =
      ((![1, 0, 0, 0, 0, 0, 0, 1] : Fin 8 → Int) i : ℂ) := by
  change AdjointHighestWeight.targetWeight
      (E8HighestWeight.e8Basis.h'
        (E8Complex.simpleEquiv i)) = _
  rw [AdjointHighestWeight.targetWeight_dynkin]
  fin_cases i <;> norm_num

/-- Every dominant highest weight occurring in the target tensor square is one
of the forty checked labels. -/
theorem exists_candidate_of_highest
    {χ : Module.Dual ℂ H} {z : T}
    (hz : z ≠ 0)
    (hzWeight : ∀ x : H, ⁅(x : L), z⁆ = χ x • z)
    (hzRaise : ∀ i, ⁅E8HighestWeight.e8Basis.e i, z⁆ = 0)
    (l : TensorDominant.Label)
    (hl : ∀ i : Fin 8,
      χ (E8HighestWeight.e8Basis.h'
        (E8Complex.simpleEquiv i)) = l i) :
    ∃ i : Fin 40, χ = candidateWeight i := by
  let w : M := HighestContraction.contraction z
  have hw : w ≠ 0 :=
    HighestContraction.contraction_ne_zero_of_highest hz hzRaise
  have hwWeight :
      ∀ x : H,
        ⁅(x : L), w⁆ =
          (χ - HighestContraction.highestWeight) x • w :=
    HighestContraction.contraction_weight hzWeight
  have hwMem :
      w ∈ genWeightSpace M
        (χ - HighestContraction.highestWeight) :=
    HighestWeightCyclic.mem_genWeightSpace_of_weight
      E8HighestWeight.e8Basis w
        (χ - HighestContraction.highestWeight) hwWeight
  have hspace :
      genWeightSpace M
          (χ - HighestContraction.highestWeight) ≠ ⊥ := by
    intro hbot
    apply hw
    have : w ∈ (⊥ : LieSubmodule ℂ H M) := hbot ▸ hwMem
    exact LieSubmodule.mem_bot w |>.mp this
  have hsupport :=
    HighestWeightCyclic.weight_eq_or_exists_lowerWeight_of_loweringCyclic_eq_top
      E8HighestWeight.e8Basis HighestContraction.highestVector
        HighestContraction.highestWeight
        (χ - HighestContraction.highestWeight)
        E8TargetCasimir.highestVector_weight
        E8TargetCharacter.highestVector_loweringCyclic_eq_top hspace
  have hbelow : TensorDominant.BelowDoubleHighest l := by
    rcases hsupport with htop | ⟨n, hn, hlower⟩
    · apply TensorDominant.below_of_sub_simpleRoots l 0
      intro j
      have hj := congrFun htop
        (E8HighestWeight.e8Basis.h'
          (E8Complex.simpleEquiv j))
      simp only [LinearMap.sub_apply] at hj
      rw [hl j, targetHighest_dynkin] at hj
      simp only [Pi.zero_apply, Nat.cast_zero]
      fin_cases j <;> norm_num [TensorDominant.doubleHighest] at hj ⊢
      · have hj' := sub_eq_iff_eq_add.mp hj
        norm_num at hj'
        exact_mod_cast hj'
      · exact_mod_cast hj
      · exact_mod_cast hj
      · exact_mod_cast hj
      · exact_mod_cast hj
      · exact_mod_cast hj
      · exact_mod_cast hj
      · have hj' := sub_eq_iff_eq_add.mp hj
        norm_num at hj'
        exact_mod_cast hj'
    · let n' : Fin 8 → Nat := fun i => n (E8Complex.simpleEquiv i)
      apply TensorDominant.below_of_sub_simpleRoots l n'
      intro j
      have hj := congrFun hlower
        (E8HighestWeight.e8Basis.h'
          (E8Complex.simpleEquiv j))
      simp only [LinearMap.sub_apply, HighestWeightCyclic.lowerWeight,
        HighestWeightCyclic.negativeWeight, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, Pi.neg_apply] at hj
      rw [hl j, targetHighest_dynkin] at hj
      simp only [nsmul_eq_mul,
        E8HighestWeight.e8Basis.baseSupp_apply_h'] at hj
      rw [← E8Complex.simpleEquiv.sum_comp] at hj
      simp_rw [E8WeightLabels.cartan_entry] at hj
      have hjComplex :
          ((l j : Int) : ℂ) =
            ((TensorDominant.doubleHighest j : Int) : ℂ) -
              ((∑ i : Fin 8,
                (n' i : Int) * CartanMatrix.E₈ i j : Int) : ℂ) := by
        push_cast
        fin_cases j <;>
          norm_num [TensorDominant.doubleHighest] at hj ⊢ <;>
          linear_combination hj
      have hj' :
          (l j : Int) =
            TensorDominant.doubleHighest j -
              ∑ i : Fin 8,
                (n' i : Int) * CartanMatrix.E₈ i j := by
        exact_mod_cast hjComplex
      exact hj'
  obtain ⟨i, hi⟩ := TensorDominant.mem_label_of_below l hbelow
  refine ⟨i, ?_⟩
  apply E8WeightLabels.cartanBasis.ext
  intro j
  rw [E8WeightLabels.cartanBasis_apply]
  change χ (E8HighestWeight.e8Basis.h'
      (E8Complex.simpleEquiv j)) =
    candidateWeight i
      (E8HighestWeight.e8Basis.h'
        (E8Complex.simpleEquiv j))
  rw [hl j]
  change (l j : ℂ) = dynkinValue (candidateWeight i) j
  rw [candidateWeight, dynkinValue_weightOfLabel]
  exact_mod_cast congrFun hi j

end

end Submission.TensorHighestWeights
