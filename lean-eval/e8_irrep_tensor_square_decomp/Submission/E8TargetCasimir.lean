import Submission.E8WeightCombinatorics
import Submission.UnitaryTarget

namespace Submission.E8TargetCasimir

open LieAlgebra LieModule
open Submission.E8Complex Submission.E8HighestWeight Submission.E8Killing
open Submission.E8Freudenthal Submission.E8FreudenthalScratch
open Submission.E8CasimirAction
open Submission.E8WeightCombinatorics Submission.AdjointHighestWeight
open Submission.UnitaryTarget Submission.TensorCasimir
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan

abbrev AdjointSquare :=
  E8Complex.AdjointSpace ⊗[ℂ] E8Complex.AdjointSpace

local instance (priority := 20000) adjointSquareLieRingModule :
    LieRingModule L AdjointSquare :=
  TensorProduct.LieModule.lieRingModule

local instance (priority := 20000) adjointSquareLieModule :
    LieModule ℂ L AdjointSquare :=
  TensorProduct.LieModule.lieModule

local instance targetAmbientAddCommGroup :
    AddCommGroup AdjointHighestWeight.TargetAmbient :=
  TensorProduct.addCommGroup

local instance targetAmbientModule :
    Module ℂ AdjointHighestWeight.TargetAmbient :=
  TensorProduct.instModule

local instance (priority := 20000) targetAmbientLieRingModule :
    LieRingModule L AdjointHighestWeight.TargetAmbient :=
  TensorProduct.LieModule.lieRingModule

local instance (priority := 20000) targetAmbientLieModule :
    LieModule ℂ L AdjointHighestWeight.TargetAmbient :=
  TensorProduct.LieModule.lieModule

local instance targetCyclicAddCommGroup :
    AddCommGroup UnitaryTarget.TargetCyclic :=
  AddSubgroupClass.toAddCommGroup UnitaryTarget.TargetCyclic

local instance targetCyclicModule : Module ℂ UnitaryTarget.TargetCyclic :=
  SubmoduleClass.module UnitaryTarget.TargetCyclic

abbrev M := UnitaryTarget.targetComplement

local instance targetComplementAddCommGroup : AddCommGroup M :=
  AddSubgroupClass.toAddCommGroup UnitaryTarget.targetComplement

local instance targetComplementModule : Module ℂ M :=
  SubmoduleClass.module UnitaryTarget.targetComplement

def targetCyclicIncl :
    UnitaryTarget.TargetCyclic →ₗ[ℂ] AdjointHighestWeight.TargetAmbient where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local instance targetCyclicFinite :
    FiniteDimensional ℂ UnitaryTarget.TargetCyclic :=
  FiniteDimensional.of_injective
    targetCyclicIncl (fun x y h => by
      apply Subtype.ext
      change (x : AdjointHighestWeight.TargetAmbient) =
        (y : AdjointHighestWeight.TargetAmbient) at h
      exact h)

def targetComplementIncl : M →ₗ[ℂ] UnitaryTarget.TargetCyclic where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local instance targetComplementFinite : FiniteDimensional ℂ M :=
  FiniteDimensional.of_injective
    targetComplementIncl (fun _ _ h => Subtype.ext h)

local notation "B" => killingForm ℂ L

local instance e8IndexNeg : InvolutiveNeg E8RootSystem.Index :=
  E8Complex.e8Pairing.indexNeg

noncomputable def highestVector : M :=
  UnitaryTarget.targetComplementEquiv.symm
    AdjointHighestWeight.targetHighestVector

theorem highestVector_ne_zero : highestVector ≠ 0 := by
  intro hzero
  apply AdjointHighestWeight.targetHighestVector_ne_zero
  have h := congrArg UnitaryTarget.targetComplementEquiv hzero
  simpa [highestVector] using h

theorem highestVector_weight (x : H) :
    ⁅(x : L), highestVector⁆ =
      AdjointHighestWeight.targetWeight x • highestVector := by
  apply UnitaryTarget.targetComplementEquiv.injective
  calc
    UnitaryTarget.targetComplementEquiv ⁅(x : L), highestVector⁆ =
        ⁅(x : L), UnitaryTarget.targetComplementEquiv highestVector⁆ :=
      UnitaryTarget.targetComplementEquiv.map_lie (x : L) highestVector
    _ = AdjointHighestWeight.targetWeight x •
        UnitaryTarget.targetComplementEquiv highestVector := by
      rw [highestVector, UnitaryTarget.targetComplementEquiv.apply_symm_apply]
      exact AdjointHighestWeight.targetHighestVector_weight x
    _ = UnitaryTarget.targetComplementEquiv
        (AdjointHighestWeight.targetWeight x • highestVector) := by
      rw [map_smul]

theorem highestVector_raising (i : E8Complex.simpleBase.support) :
    ⁅E8HighestWeight.e8Basis.e i, highestVector⁆ = 0 := by
  apply UnitaryTarget.targetComplementEquiv.injective
  calc
    UnitaryTarget.targetComplementEquiv
        ⁅E8HighestWeight.e8Basis.e i, highestVector⁆ =
        ⁅E8HighestWeight.e8Basis.e i,
          UnitaryTarget.targetComplementEquiv highestVector⁆ :=
      UnitaryTarget.targetComplementEquiv.map_lie
        (E8HighestWeight.e8Basis.e i) highestVector
    _ = 0 := by
      rw [highestVector, UnitaryTarget.targetComplementEquiv.apply_symm_apply]
      exact AdjointHighestWeight.targetHighestVector_raising i
    _ = UnitaryTarget.targetComplementEquiv 0 := (map_zero _).symm

theorem highestVector_raising_positive {a : E8RootSystem.Index}
    (ha : a ∈ Submission.HighestWeightData.positiveRoots) :
    ⁅(chosenRootTriple a).e, highestVector⁆ = 0 :=
  chosenRootTriple_e_annihilates_of_simple highestVector_raising ha

theorem cartan_action (i : Fin 8) :
    ⁅(E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i) : L), highestVector⁆ =
      ((![1, 0, 0, 0, 0, 0, 0, 1] : Fin 8 → ℂ) i) • highestVector := by
  rw [highestVector_weight, AdjointHighestWeight.targetWeight_dynkin]

theorem cartan_double_sum :
    (∑ i : Fin 8, ∑ j : Fin 8,
        (Submission.AmbientDominant.inverseCartan i j : ℂ) •
          ⁅(E8HighestWeight.e8Basis.h'
              (E8Complex.simpleEquiv i) : L),
            ⁅(E8HighestWeight.e8Basis.h'
                (E8Complex.simpleEquiv j) : L), highestVector⁆⁆) =
      (10 : ℂ) • highestVector := by
  have hterm (i j : Fin 8) :
      (Submission.AmbientDominant.inverseCartan i j : ℂ) •
          ⁅(E8HighestWeight.e8Basis.h'
              (E8Complex.simpleEquiv i) : L),
            ⁅(E8HighestWeight.e8Basis.h'
                (E8Complex.simpleEquiv j) : L), highestVector⁆⁆ =
        ((Submission.AmbientDominant.inverseCartan i j : ℂ) *
          ((![1, 0, 0, 0, 0, 0, 0, 1] : Fin 8 → ℂ) j *
            (![1, 0, 0, 0, 0, 0, 0, 1] : Fin 8 → ℂ) i)) •
          highestVector := by
    rw [cartan_action, lie_smul, cartan_action, smul_smul, smul_smul]
    ring_nf
  let scalar : Fin 8 → Fin 8 → ℂ := fun i j =>
    (Submission.AmbientDominant.inverseCartan i j : ℂ) *
      ((![1, 0, 0, 0, 0, 0, 0, 1] : Fin 8 → ℂ) j *
        (![1, 0, 0, 0, 0, 0, 0, 1] : Fin 8 → ℂ) i)
  calc
    (∑ i : Fin 8, ∑ j : Fin 8,
        (Submission.AmbientDominant.inverseCartan i j : ℂ) •
          ⁅(E8HighestWeight.e8Basis.h'
              (E8Complex.simpleEquiv i) : L),
            ⁅(E8HighestWeight.e8Basis.h'
                (E8Complex.simpleEquiv j) : L), highestVector⁆⁆) =
        ∑ i : Fin 8, ∑ j : Fin 8, scalar i j • highestVector := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact hterm i j
    _ = ∑ i : Fin 8, (∑ j : Fin 8, scalar i j) • highestVector := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_smul]
    _ = (∑ i : Fin 8, ∑ j : Fin 8, scalar i j) • highestVector := by
      rw [Finset.sum_smul]
    _ = (10 : ℂ) • highestVector := by
      congr 1
      norm_num [scalar, Submission.AmbientDominant.inverseCartan,
        Fin.sum_univ_succ]

theorem targetWeight_rootCoroot (a : E8RootSystem.Index) :
    AdjointHighestWeight.targetWeight (rootCoroot a) =
      ((E8RootSystem.simpleCoeff a 0 +
        E8RootSystem.simpleCoeff a 7 : ℤ) : ℂ) := by
  rw [apply_rootCoroot]
  simp_rw [dynkinValue, AdjointHighestWeight.targetWeight_dynkin]
  simp [Fin.sum_univ_succ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem positive_root_linear_sum :
    ∑ a ∈ Submission.HighestWeightData.positiveRoots,
        (E8RootSystem.simpleCoeff a 0 +
          E8RootSystem.simpleCoeff a 7) = 150 := by
  decide

theorem root_pair_action {a : E8RootSystem.Index}
    (ha : a ∈ Submission.HighestWeightData.positiveRoots) :
    ⁅(chosenRootTriple a).e, ⁅(chosenRootTriple a).f, highestVector⁆⁆ +
        ⁅(chosenRootTriple (-a)).e,
          ⁅(chosenRootTriple (-a)).f, highestVector⁆⁆ =
      AdjointHighestWeight.targetWeight (rootCoroot a) • highestVector := by
  rw [Submission.E8CasimirPairs.chosenRootTriple_neg_double_lie]
  rw [highestVector_raising_positive ha]
  simp only [lie_zero, add_zero]
  calc
    ⁅(chosenRootTriple a).e, ⁅(chosenRootTriple a).f, highestVector⁆⁆ =
        ⁅⁅(chosenRootTriple a).e, (chosenRootTriple a).f⁆, highestVector⁆ +
          ⁅(chosenRootTriple a).f,
            ⁅(chosenRootTriple a).e, highestVector⁆⁆ := by
      rw [leibniz_lie]
    _ = ⁅(chosenRootTriple a).h, highestVector⁆ := by
      rw [(chosenRootTriple a).triple.lie_e_f,
        highestVector_raising_positive ha, lie_zero, add_zero]
    _ = AdjointHighestWeight.targetWeight (rootCoroot a) • highestVector := by
      rw [chosenRootTriple_h]
      exact highestVector_weight (rootCoroot a)

theorem root_double_sum :
    (∑ a : E8RootSystem.Index,
        ⁅(chosenRootTriple a).e, ⁅(chosenRootTriple a).f, highestVector⁆⁆) =
      (150 : ℂ) • highestVector := by
  rw [Submission.E8CasimirPairs.sum_roots_eq_sum_positive_pairs]
  calc
    (∑ a ∈ Submission.HighestWeightData.positiveRoots,
        (⁅(chosenRootTriple a).e,
            ⁅(chosenRootTriple a).f, highestVector⁆⁆ +
          ⁅(chosenRootTriple (-a)).e,
            ⁅(chosenRootTriple (-a)).f, highestVector⁆⁆)) =
        ∑ a ∈ Submission.HighestWeightData.positiveRoots,
          AdjointHighestWeight.targetWeight (rootCoroot a) • highestVector := by
      apply Finset.sum_congr rfl
      intro a ha
      exact root_pair_action ha
    _ = (∑ a ∈ Submission.HighestWeightData.positiveRoots,
          AdjointHighestWeight.targetWeight (rootCoroot a)) • highestVector := by
      rw [Finset.sum_smul]
  congr 1
  simp_rw [targetWeight_rootCoroot]
  exact_mod_cast positive_root_linear_sum

theorem scaledCasimir_highestVector :
    (60 : ℂ) • casimir (M := M) B
        (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L) highestVector =
      (160 : ℂ) • highestVector := by
  rw [E8CasimirAction.scaledCasimir_action, cartan_double_sum,
    root_double_sum]
  module

theorem casimir_highestVector :
    casimir (M := M) B
        (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L) highestVector =
      (8 / 3 : ℂ) • highestVector := by
  apply (smul_right_injective M (by norm_num : (60 : ℂ) ≠ 0))
  change (60 : ℂ) •
      casimir (M := M) B
        (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L) highestVector =
    (60 : ℂ) • ((8 / 3 : ℂ) • highestVector)
  rw [scaledCasimir_highestVector, smul_smul]
  norm_num

theorem casimir_eq :
    casimir (M := M) B
        (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L) =
      (8 / 3 : ℂ) • LinearMap.id := by
  letI : Nontrivial M := ⟨⟨highestVector, 0, highestVector_ne_zero⟩⟩
  have hsymm : (killingForm ℂ L).IsSymm := by
    constructor
    intro x y
    simpa [killingForm] using
      (LieModule.traceForm_isSymm ℂ L L).eq x y
  exact casimir_eq_smul_id_of_apply B
    (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L) hsymm
    (LieModule.traceForm_lieInvariant ℂ L L)
    UnitaryTarget.targetComplement_isIrreducible highestVector_ne_zero
      casimir_highestVector

theorem scaledCasimir_scalar (m : M) :
    (∑ i : Fin 8, ∑ j : Fin 8,
        (Submission.AmbientDominant.inverseCartan i j : ℂ) •
          ⁅(E8HighestWeight.e8Basis.h'
              (E8Complex.simpleEquiv i) : L),
            ⁅(E8HighestWeight.e8Basis.h'
                (E8Complex.simpleEquiv j) : L), m⁆⁆) +
      ∑ a : E8RootSystem.Index,
        ⁅(chosenRootTriple a).e, ⁅(chosenRootTriple a).f, m⁆⁆ =
      (160 : ℂ) • m := by
  rw [← E8CasimirAction.scaledCasimir_action, casimir_eq]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
  norm_num

end

end Submission.E8TargetCasimir
