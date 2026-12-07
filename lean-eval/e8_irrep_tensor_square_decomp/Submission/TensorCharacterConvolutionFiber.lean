import Submission.TensorCharacterConvolutionCore

namespace Submission.TensorCharacterConvolution

open LieModule Module
open Submission.E8Complex Submission.E8HighestWeight
open Submission.E8OrbitData Submission.E8OrbitSemantics
open Submission.E8WeightLabels Submission.E8WeylReduce

noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 200000

local instance targetComplementAddCommGroupFiber : AddCommGroup M :=
  E8TargetWeights.targetComplementAddCommGroup

local instance targetComplementModuleFiber : Module ℂ M :=
  E8TargetWeights.targetComplementModule

local instance targetComplementFiniteFiber : FiniteDimensional ℂ M :=
  E8TargetWeights.targetComplementFinite

local instance dualDecidableEqFiber : DecidableEq (Module.Dual ℂ H) :=
  Classical.decEq _

noncomputable local instance orbitWeightBasisFintypeFiber
    (i : OrbitIndex) :
    Fintype
      (Module.Free.ChooseBasisIndex ℂ
        (genWeightSpace M
          (orbitWeight i : Module.Dual ℂ H))) :=
  Module.Free.ChooseBasisIndex.fintype ℂ _

theorem natCard_orbit_basis_fiber (i j : OrbitIndex)
    (ν : Module.Dual ℂ H) :
    Nat.card
        {_a :
          Module.Free.ChooseBasisIndex ℂ
              (genWeightSpace M
                (orbitWeight i : Module.Dual ℂ H)) ×
            Module.Free.ChooseBasisIndex ℂ
              (genWeightSpace M
                (orbitWeight j : Module.Dual ℂ H)) //
          (orbitWeight i : Module.Dual ℂ H) +
            (orbitWeight j : Module.Dual ℂ H) = ν} =
      if (orbitWeight i : Module.Dual ℂ H) +
          (orbitWeight j : Module.Dual ℂ H) = ν then
        nodeMultiplicity orbitNodes[(i : Nat)]! *
          nodeMultiplicity orbitNodes[(j : Nat)]!
      else 0 := by
  classical
  by_cases h :
      (orbitWeight i : Module.Dual ℂ H) +
        (orbitWeight j : Module.Dual ℂ H) = ν
  · rw [if_pos h]
    let e :
        {_a :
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
          {_a :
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
  · rw [if_neg h, Nat.card_eq_fintype_card,
      Fintype.card_eq_zero_iff]
    exact ⟨fun a => h a.property⟩

end

end Submission.TensorCharacterConvolution
