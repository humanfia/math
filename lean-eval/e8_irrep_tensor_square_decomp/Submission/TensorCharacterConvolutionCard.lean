import Submission.TensorCharacterConvolutionFiber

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

local instance targetComplementAddCommGroupTail : AddCommGroup M :=
  E8TargetWeights.targetComplementAddCommGroup

local instance targetComplementModuleTail : Module ℂ M :=
  E8TargetWeights.targetComplementModule

local instance targetComplementFiniteTail : FiniteDimensional ℂ M :=
  E8TargetWeights.targetComplementFinite

local instance (priority := 20000) targetAmbientNormedTail :
    NormedAddCommGroup AdjointHighestWeight.TargetAmbient :=
  UnitaryTarget.targetAmbientMetricNormedAddCommGroup

local instance (priority := 20000) targetAmbientInnerTail :
    InnerProductSpace ℂ AdjointHighestWeight.TargetAmbient :=
  UnitaryTarget.targetAmbientMetricInnerProductSpace

local instance targetCyclicInnerTail :
    InnerProductSpace ℂ UnitaryTarget.TargetCyclic :=
  UnitaryTarget.targetCyclicInner

local instance targetComplementInnerTail : InnerProductSpace ℂ M :=
  UnitaryTarget.targetComplementInner

local instance dualDecidableEqTail : DecidableEq (Module.Dual ℂ H) :=
  Classical.decEq _

noncomputable local instance orbitWeightBasisFintypeTail
    (i : OrbitIndex) :
    Fintype
      (Module.Free.ChooseBasisIndex ℂ
        (genWeightSpace M
          (orbitWeight i : Module.Dual ℂ H))) :=
  Module.Free.ChooseBasisIndex.fintype ℂ _

noncomputable local instance orbitBasisIndexFintypeTail :
    Fintype OrbitBasisIndex :=
  inferInstance

noncomputable local instance targetWeightIndexFintypeTail :
    Fintype (TensorWeightBasis.WeightIndex (M := M)) :=
  Fintype.ofEquiv OrbitBasisIndex orbitBasisIndexEquiv

noncomputable def orbitFiberBlockEquiv (ν : Module.Dual ℂ H) :
    {a : OrbitBasisIndex × OrbitBasisIndex //
      orbitIndexWeight a = ν} ≃
      Σ i : OrbitIndex, Σ j : OrbitIndex,
        {_a :
          Module.Free.ChooseBasisIndex ℂ
              (genWeightSpace M
                (orbitWeight i : Module.Dual ℂ H)) ×
            Module.Free.ChooseBasisIndex ℂ
              (genWeightSpace M
                (orbitWeight j : Module.Dual ℂ H)) //
          (orbitWeight i : Module.Dual ℂ H) +
            (orbitWeight j : Module.Dual ℂ H) = ν} where
  toFun a :=
    ⟨a.1.1.1, a.1.2.1,
      ⟨(a.1.1.2, a.1.2.2), a.2⟩⟩
  invFun a :=
    ⟨(⟨a.1, a.2.2.1.1⟩, ⟨a.2.1, a.2.2.1.2⟩), a.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-
theorem natCard_orbit_index_fiber (ν : Module.Dual ℂ H) :
    Nat.card
        {a : OrbitBasisIndex × OrbitBasisIndex //
          orbitIndexWeight a = ν} =
      ∑ i : OrbitIndex, ∑ j : OrbitIndex,
        if (orbitWeight i : Module.Dual ℂ H) +
            (orbitWeight j : Module.Dual ℂ H) = ν then
          nodeMultiplicity orbitNodes[(i : Nat)]! *
            nodeMultiplicity orbitNodes[(j : Nat)]!
        else 0 := by
  classical
  rw [Nat.card_congr (orbitFiberBlockEquiv ν),
    Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h :
      (orbitWeight i : Module.Dual ℂ H) +
        (orbitWeight j : Module.Dual ℂ H) = ν
  · rw [if_pos h]
    let e :
        {a :
          Module.Free.ChooseBasisIndex ℂ
              (genWeightSpace M
                (orbitWeight i : Module.Dual ℂ H)) ×
            Module.Free.ChooseBasisIndex ℂ
              (genWeightSpace M
                (orbitWeight j : Module.Dual ℂ H)) //
          (orbitWeight i : Module.Dual ℂ H) +
            (orbitWeight j : Module.Dual ℂ H) = ν} ≃
          Module.Free.ChooseBasisIndex ℂ
              (genWeightSpace M
                (orbitWeight i : Module.Dual ℂ H)) ×
            Module.Free.ChooseBasisIndex ℂ
              (genWeightSpace M
                (orbitWeight j : Module.Dual ℂ H)) :=
      { toFun := fun a => a.val
        invFun := fun a => ⟨a, h⟩
        left_inv := fun a => Subtype.ext rfl
        right_inv := fun _ => rfl }
    have hmi :
        Module.finrank ℂ
            (genWeightSpace M
              (orbitWeight i : Module.Dual ℂ H)) =
          nodeMultiplicity orbitNodes[(i : Nat)]! := by
      change E8FreudenthalFormula.multiplicity (M := M)
          (weightOfLabel orbitNodes[(i : Nat)]!.label.get) =
        nodeMultiplicity orbitNodes[(i : Nat)]!
      exact E8OrbitSemantics.orbitNodeMultiplicity_runtime i
    have hmj :
        Module.finrank ℂ
            (genWeightSpace M
              (orbitWeight j : Module.Dual ℂ H)) =
          nodeMultiplicity orbitNodes[(j : Nat)]! := by
      change E8FreudenthalFormula.multiplicity (M := M)
          (weightOfLabel orbitNodes[(j : Nat)]!.label.get) =
        nodeMultiplicity orbitNodes[(j : Nat)]!
      exact E8OrbitSemantics.orbitNodeMultiplicity_runtime j
    calc
      Nat.card
          {a :
            Module.Free.ChooseBasisIndex ℂ
                (genWeightSpace M
                  (orbitWeight i : Module.Dual ℂ H)) ×
              Module.Free.ChooseBasisIndex ℂ
                (genWeightSpace M
                  (orbitWeight j : Module.Dual ℂ H)) //
            (orbitWeight i : Module.Dual ℂ H) +
              (orbitWeight j : Module.Dual ℂ H) = ν} =
          Nat.card
            (Module.Free.ChooseBasisIndex ℂ
                (genWeightSpace M
                  (orbitWeight i : Module.Dual ℂ H)) ×
              Module.Free.ChooseBasisIndex ℂ
                (genWeightSpace M
                  (orbitWeight j : Module.Dual ℂ H))) :=
        Nat.card_congr e
      _ =
          Nat.card
              (Module.Free.ChooseBasisIndex ℂ
                (genWeightSpace M
                  (orbitWeight i : Module.Dual ℂ H))) *
            Nat.card
              (Module.Free.ChooseBasisIndex ℂ
                (genWeightSpace M
                  (orbitWeight j : Module.Dual ℂ H))) := by
        simp only [Nat.card_prod]
      _ =
          Module.finrank ℂ
              (genWeightSpace M
                (orbitWeight i : Module.Dual ℂ H)) *
            Module.finrank ℂ
              (genWeightSpace M
                (orbitWeight j : Module.Dual ℂ H)) := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          ← Module.finrank_eq_card_chooseBasisIndex,
          ← Module.finrank_eq_card_chooseBasisIndex]
      _ =
          nodeMultiplicity orbitNodes[(i : Nat)]! *
            nodeMultiplicity orbitNodes[(j : Nat)]! :=
        congrArg₂ (· * ·) hmi hmj
  · rw [if_neg h]
    rw [card_eq_zero_iff]
    exact ⟨fun a => h a.property⟩
-/

theorem natCard_orbit_index_fiber (ν : Module.Dual ℂ H) :
    Nat.card
        {a : OrbitBasisIndex × OrbitBasisIndex //
          orbitIndexWeight a = ν} =
      ∑ i : OrbitIndex, ∑ j : OrbitIndex,
        if (orbitWeight i : Module.Dual ℂ H) +
            (orbitWeight j : Module.Dual ℂ H) = ν then
          nodeMultiplicity orbitNodes[(i : Nat)]! *
            nodeMultiplicity orbitNodes[(j : Nat)]!
        else 0 := by
  classical
  rw [Nat.card_congr (orbitFiberBlockEquiv ν),
    Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  exact natCard_orbit_basis_fiber i j ν

/-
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
  rw [Nat.card_eq_fintype_card]
  exact card_orbit_index_fiber ν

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
-/

end

end Submission.TensorCharacterConvolution
