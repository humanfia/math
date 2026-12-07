import Submission.E8FreudenthalData

namespace Submission.E8FreudenthalScratch

open LieAlgebra LieModule RootPairing
open Submission.E8Complex Submission.E8HighestWeight Submission.E8Killing
open Submission.GeckAdjoint

noncomputable section

theorem killing_coroot_self (a : E8RootSystem.Index) :
    killingForm ℂ L (rootCoroot a : L) (rootCoroot a : L) = 120 := by
  rw [rootCoroot_eq_sum_simple]
  change killingForm ℂ L
      (∑ i : Fin 8, (E8RootSystem.simpleCoeff a i : ℂ) •
        (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i) : L))
      (∑ i : Fin 8, (E8RootSystem.simpleCoeff a i : ℂ) •
        (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i) : L)) = 120
  simp only [map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  simp_rw [killingForm_h'_simple]
  have hsym (i j : Fin 8) : CartanMatrix.E₈ i j = CartanMatrix.E₈ j i := by
    fin_cases i <;> fin_cases j <;> decide
  have hquad :
      (∑ i : Fin 8, ∑ j : Fin 8,
        (E8RootSystem.simpleCoeff a i : ℂ) *
          (E8RootSystem.simpleCoeff a j : ℂ) *
            (CartanMatrix.E₈ i j : ℂ)) = 2 := by
    exact_mod_cast simpleCoeff_cartan_self a
  calc
    ∑ i : Fin 8, (E8RootSystem.simpleCoeff a i : ℂ) *
          ∑ j : Fin 8, (E8RootSystem.simpleCoeff a j : ℂ) *
            (60 * (CartanMatrix.E₈ j i : ℂ)) =
        ∑ i : Fin 8, ∑ j : Fin 8, 60 *
          ((E8RootSystem.simpleCoeff a i : ℂ) *
            (E8RootSystem.simpleCoeff a j : ℂ) *
              (CartanMatrix.E₈ i j : ℂ)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hsym j i]
      ring
    _ = 60 * (∑ i : Fin 8, ∑ j : Fin 8,
          (E8RootSystem.simpleCoeff a i : ℂ) *
            (E8RootSystem.simpleCoeff a j : ℂ) *
              (CartanMatrix.E₈ i j : ℂ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = 120 := by rw [hquad]; norm_num

end

end Submission.E8FreudenthalScratch
