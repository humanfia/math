import Submission.TensorCharacterConvolutionCard

namespace Submission.TensorCharacterConvolution

open LieModule Module
open Submission.E8Complex Submission.E8HighestWeight
open Submission.E8OrbitData Submission.E8OrbitSemantics
open Submission.E8WeightLabels Submission.E8WeylReduce
open Submission.TensorHighestWeights Submission.TensorRecurrenceData
open scoped TensorProduct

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

local instance (priority := 20000) targetAmbientNormedFinal :
    NormedAddCommGroup AdjointHighestWeight.TargetAmbient :=
  UnitaryTarget.targetAmbientMetricNormedAddCommGroup

local instance (priority := 20000) targetAmbientInnerFinal :
    InnerProductSpace ℂ AdjointHighestWeight.TargetAmbient :=
  UnitaryTarget.targetAmbientMetricInnerProductSpace

local instance targetCyclicInnerFinal :
    InnerProductSpace ℂ UnitaryTarget.TargetCyclic :=
  UnitaryTarget.targetCyclicInner

local instance targetComplementInnerFinal : InnerProductSpace ℂ M :=
  UnitaryTarget.targetComplementInner

local instance dualDecidableEqFinal : DecidableEq (Module.Dual ℂ H) :=
  Classical.decEq _

noncomputable local instance orbitWeightBasisFintypeFinal
    (i : OrbitIndex) :
    Fintype
      (Module.Free.ChooseBasisIndex ℂ
        (genWeightSpace M
          (orbitWeight i : Module.Dual ℂ H))) :=
  Module.Free.ChooseBasisIndex.fintype ℂ _

noncomputable local instance orbitBasisIndexFintypeFinal :
    Fintype OrbitBasisIndex :=
  inferInstance

noncomputable local instance targetWeightIndexFintypeFinal :
    Fintype (TensorWeightBasis.WeightIndex (M := M)) :=
  Fintype.ofEquiv OrbitBasisIndex orbitBasisIndexEquiv

theorem finrank_tensor_genWeightSpace_eq_double_sum
    (ν : Module.Dual ℂ H) :
    Module.finrank ℂ (genWeightSpace T ν) =
      ∑ i : OrbitIndex, ∑ j : OrbitIndex,
        if (orbitWeight i : Module.Dual ℂ H) +
            (orbitWeight j : Module.Dual ℂ H) = ν then
          nodeMultiplicity orbitNodes[(i : Nat)]! *
            nodeMultiplicity orbitNodes[(j : Nat)]!
        else 0 := by
  rw [TensorWeightBasis.finrank_tensor_genWeightSpace_eq_card
    UnitaryTarget.targetComplementUnitary]
  rw [← Nat.card_eq_fintype_card]
  rw [Nat.card_congr (tensorIndexFiberEquiv ν).symm]
  exact natCard_orbit_index_fiber ν

theorem orbit_weight_sum_eq_iff (i j : OrbitIndex)
    (p : PackedLabel) :
    (orbitWeight i : Module.Dual ℂ H) +
          (orbitWeight j : Module.Dual ℂ H) =
        weightOfLabel p.get ↔
      add orbitNodes[(i : Nat)]!.label
        orbitNodes[(j : Nat)]!.label = p := by
  rw [show (orbitWeight i : Module.Dual ℂ H) =
      weightOfLabel orbitNodes[(i : Nat)]!.label.get by rfl,
    show (orbitWeight j : Module.Dual ℂ H) =
      weightOfLabel orbitNodes[(j : Nat)]!.label.get by rfl,
    weightOfLabel_add]
  constructor
  · intro h
    have hget :=
      E8WeightLabels.weightOfLabel_injective h
    have hpacked := congrArg PackedLabel.ofLabel hget
    simpa using hpacked
  · intro h
    rw [h]

theorem finrank_tensor_genWeightSpace_eq_tensorMultiplicity
    (p : PackedLabel) :
    Module.finrank ℂ
        (genWeightSpace T (weightOfLabel p.get)) =
      tensorMultiplicity p := by
  rw [finrank_tensor_genWeightSpace_eq_double_sum]
  simp_rw [orbit_weight_sum_eq_iff, add_eq_iff_eq_sub]
  rw [tensorMultiplicity]
  apply Finset.sum_congr rfl
  intro i _
  rw [lookupMultiplicity_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : orbitNodes[(j : Nat)]!.label =
      sub p orbitNodes[(i : Nat)]!.label
  · simp_all only [if_true]
  · simp_all only [if_false, mul_zero]

theorem candidate_multiplicity (d : Fin 40) :
    Module.finrank ℂ (genWeightSpace T (candidateWeight d)) =
      tensorMultiplicity (label d) := by
  rw [candidateWeight_eq_dataWeight, TensorCasimirData.weight]
  exact finrank_tensor_genWeightSpace_eq_tensorMultiplicity (label d)

end

end Submission.TensorCharacterConvolution
