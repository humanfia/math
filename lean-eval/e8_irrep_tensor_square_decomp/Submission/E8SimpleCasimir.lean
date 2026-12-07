import Submission.E8FreudenthalFormula
import Submission.E8CasimirAction

namespace Submission.E8SimpleCasimir

open LieAlgebra LieModule
open Submission.E8Complex Submission.E8HighestWeight Submission.E8Killing
open Submission.E8Freudenthal Submission.E8FreudenthalScratch
open Submission.E8CasimirAction Submission.E8WeightCombinatorics
open Submission.TensorCasimir

noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan
abbrev Weight := Module.Dual ℂ H

local notation "B" => killingForm ℂ L

local instance e8IndexNeg : InvolutiveNeg E8RootSystem.Index :=
  E8Complex.e8Pairing.indexNeg

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  [LieRingModule L M] [LieModule ℂ L M]

theorem raising_positive {v : M}
    (hvRaise : ∀ i, ⁅E8HighestWeight.e8Basis.e i, v⁆ = 0)
    {a : E8RootSystem.Index}
    (ha : a ∈ HighestWeightData.positiveRoots) :
    ⁅(chosenRootTriple a).e, v⁆ = 0 :=
  chosenRootTriple_e_annihilates_of_simple hvRaise ha

theorem cartan_double_sum {v : M} {χ : Weight}
    (hvWeight : ∀ x : H, ⁅(x : L), v⁆ = χ x • v) :
    (∑ i : Fin 8, ∑ j : Fin 8,
        (AmbientDominant.inverseCartan i j : ℂ) •
          ⁅(E8HighestWeight.e8Basis.h'
              (E8Complex.simpleEquiv i) : L),
            ⁅(E8HighestWeight.e8Basis.h'
                (E8Complex.simpleEquiv j) : L), v⁆⁆) =
      E8FreudenthalFormula.cartanQuadratic χ • v := by
  have hterm (i j : Fin 8) :
      (AmbientDominant.inverseCartan i j : ℂ) •
          ⁅(E8HighestWeight.e8Basis.h'
              (E8Complex.simpleEquiv i) : L),
            ⁅(E8HighestWeight.e8Basis.h'
                (E8Complex.simpleEquiv j) : L), v⁆⁆ =
        ((AmbientDominant.inverseCartan i j : ℂ) *
          dynkinValue χ i * dynkinValue χ j) • v := by
    rw [hvWeight, lie_smul, hvWeight, smul_smul, smul_smul]
    congr 1
    simp only [dynkinValue]
    ring
  rw [E8FreudenthalFormula.cartanQuadratic]
  calc
    (∑ i : Fin 8, ∑ j : Fin 8,
        (AmbientDominant.inverseCartan i j : ℂ) •
          ⁅(E8HighestWeight.e8Basis.h'
              (E8Complex.simpleEquiv i) : L),
            ⁅(E8HighestWeight.e8Basis.h'
                (E8Complex.simpleEquiv j) : L), v⁆⁆) =
        ∑ i : Fin 8, ∑ j : Fin 8,
          ((AmbientDominant.inverseCartan i j : ℂ) *
            dynkinValue χ i * dynkinValue χ j) • v := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact hterm i j
    _ = ∑ i : Fin 8, (∑ j : Fin 8,
          (AmbientDominant.inverseCartan i j : ℂ) *
            dynkinValue χ i * dynkinValue χ j) • v := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_smul]
    _ = (∑ i : Fin 8, ∑ j : Fin 8,
          (AmbientDominant.inverseCartan i j : ℂ) *
            dynkinValue χ i * dynkinValue χ j) • v := by
      rw [Finset.sum_smul]

theorem root_pair_action {v : M} {χ : Weight}
    (hvWeight : ∀ x : H, ⁅(x : L), v⁆ = χ x • v)
    (hvRaise : ∀ i, ⁅E8HighestWeight.e8Basis.e i, v⁆ = 0)
    {a : E8RootSystem.Index}
    (ha : a ∈ HighestWeightData.positiveRoots) :
    ⁅(chosenRootTriple a).e, ⁅(chosenRootTriple a).f, v⁆⁆ +
        ⁅(chosenRootTriple (-a)).e,
          ⁅(chosenRootTriple (-a)).f, v⁆⁆ =
      χ (rootCoroot a) • v := by
  rw [E8CasimirPairs.chosenRootTriple_neg_double_lie]
  rw [raising_positive hvRaise ha]
  simp only [lie_zero, add_zero]
  calc
    ⁅(chosenRootTriple a).e, ⁅(chosenRootTriple a).f, v⁆⁆ =
        ⁅⁅(chosenRootTriple a).e, (chosenRootTriple a).f⁆, v⁆ +
          ⁅(chosenRootTriple a).f,
            ⁅(chosenRootTriple a).e, v⁆⁆ := by
      rw [leibniz_lie]
    _ = ⁅(chosenRootTriple a).h, v⁆ := by
      rw [(chosenRootTriple a).triple.lie_e_f,
        raising_positive hvRaise ha, lie_zero, add_zero]
    _ = χ (rootCoroot a) • v := by
      rw [chosenRootTriple_h]
      exact hvWeight (rootCoroot a)

theorem root_double_sum {v : M} {χ : Weight}
    (hvWeight : ∀ x : H, ⁅(x : L), v⁆ = χ x • v)
    (hvRaise : ∀ i, ⁅E8HighestWeight.e8Basis.e i, v⁆ = 0) :
    (∑ a : E8RootSystem.Index,
        ⁅(chosenRootTriple a).e, ⁅(chosenRootTriple a).f, v⁆⁆) =
      E8FreudenthalFormula.rootLinear χ • v := by
  rw [E8CasimirPairs.sum_roots_eq_sum_positive_pairs]
  rw [E8FreudenthalFormula.rootLinear]
  calc
    (∑ a ∈ HighestWeightData.positiveRoots,
        (⁅(chosenRootTriple a).e,
            ⁅(chosenRootTriple a).f, v⁆⁆ +
          ⁅(chosenRootTriple (-a)).e,
            ⁅(chosenRootTriple (-a)).f, v⁆⁆)) =
        ∑ a ∈ HighestWeightData.positiveRoots,
          χ (rootCoroot a) • v := by
      apply Finset.sum_congr rfl
      intro a ha
      exact root_pair_action hvWeight hvRaise ha
    _ = (∑ a ∈ HighestWeightData.positiveRoots,
          χ (rootCoroot a)) • v := by
      rw [Finset.sum_smul]

theorem scaledCasimir_highest {v : M} {χ : Weight}
    (hvWeight : ∀ x : H, ⁅(x : L), v⁆ = χ x • v)
    (hvRaise : ∀ i, ⁅E8HighestWeight.e8Basis.e i, v⁆ = 0) :
    (60 : ℂ) • casimir (M := M) B
        (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L) v =
      (E8FreudenthalFormula.cartanQuadratic χ +
        E8FreudenthalFormula.rootLinear χ) • v := by
  rw [E8CasimirAction.scaledCasimir_action,
    cartan_double_sum hvWeight, root_double_sum hvWeight hvRaise,
    add_smul]

theorem scaledCasimir_scalar_of_highest
    [FiniteDimensional ℂ M]
    (irreducible : LieModule.IsIrreducible ℂ L M)
    {v : M} (hv : v ≠ 0) {χ : Weight}
    (hvWeight : ∀ x : H, ⁅(x : L), v⁆ = χ x • v)
    (hvRaise : ∀ i, ⁅E8HighestWeight.e8Basis.e i, v⁆ = 0) :
    ∀ m : M,
      (∑ i : Fin 8, ∑ j : Fin 8,
          (AmbientDominant.inverseCartan i j : ℂ) •
            ⁅(E8HighestWeight.e8Basis.h'
                (E8Complex.simpleEquiv i) : L),
              ⁅(E8HighestWeight.e8Basis.h'
                  (E8Complex.simpleEquiv j) : L), m⁆⁆) +
        ∑ a : E8RootSystem.Index,
          ⁅(chosenRootTriple a).e, ⁅(chosenRootTriple a).f, m⁆⁆ =
      (E8FreudenthalFormula.cartanQuadratic χ +
        E8FreudenthalFormula.rootLinear χ) • m := by
  let scalar :=
    E8FreudenthalFormula.cartanQuadratic χ +
      E8FreudenthalFormula.rootLinear χ
  have hcasV :
      casimir (M := M) B
          (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L) v =
        (scalar / 60) • v := by
    apply (smul_right_injective M (by norm_num : (60 : ℂ) ≠ 0))
    change (60 : ℂ) •
        casimir (M := M) B
          (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L) v =
      (60 : ℂ) • ((scalar / 60) • v)
    rw [scaledCasimir_highest hvWeight hvRaise]
    rw [smul_smul]
    congr 1
    ring
  letI : Nontrivial M := ⟨⟨v, 0, hv⟩⟩
  have hsymm : (killingForm ℂ L).IsSymm := by
    constructor
    intro x y
    simpa [killingForm] using
      (LieModule.traceForm_isSymm ℂ L L).eq x y
  have hcas :
      casimir (M := M) B
          (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L) =
        (scalar / 60) • LinearMap.id :=
    casimir_eq_smul_id_of_apply B
      (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L)
      hsymm (LieModule.traceForm_lieInvariant ℂ L L)
      irreducible hv hcasV
  intro m
  rw [← E8CasimirAction.scaledCasimir_action, hcas]
  change (60 : ℂ) • ((scalar / 60) • m) = scalar • m
  rw [smul_smul]
  congr 1
  ring

end

end Submission.E8SimpleCasimir
