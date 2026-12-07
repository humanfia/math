import Submission.E8CasimirRoot

namespace Submission.E8CasimirCartan

open LieAlgebra LieModule RootPairing
open Submission.E8Complex Submission.E8HighestWeight Submission.E8Killing
open Submission.E8Freudenthal Submission.E8CasimirElement

noncomputable section

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan

local notation "B" => killingForm ℂ L

set_option maxRecDepth 4000

theorem inverseCartan_mul_cartan (j k : Fin 8) :
    ∑ i : Fin 8,
        (Submission.AmbientDominant.inverseCartan i j : ℂ) *
          (CartanMatrix.E₈ i k : ℂ) = if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;>
    norm_num [Submission.AmbientDominant.inverseCartan, CartanMatrix.E₈,
      Fin.sum_univ_succ]

theorem tensorToEnd_cartanTensor_simple (k : Fin 8) :
    tensorToEnd B cartanTensor
        (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv k) : L) =
      (60 : ℂ) •
        (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv k) : L) := by
  simp only [cartanTensor, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, tensorToEnd_tmul, killingForm_h'_simple,
    smul_smul]
  rw [Finset.sum_comm]
  calc
    (∑ j : Fin 8, ∑ i : Fin 8,
        ((Submission.AmbientDominant.inverseCartan i j : ℂ) *
          (60 * (CartanMatrix.E₈ i k : ℂ))) •
            (E8HighestWeight.e8Basis.h'
              (E8Complex.simpleEquiv j) : L)) =
        ∑ j : Fin 8, (60 * (if j = k then (1 : ℂ) else 0)) •
          (E8HighestWeight.e8Basis.h'
            (E8Complex.simpleEquiv j) : L) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_smul]
      apply congrArg (fun c : ℂ ↦ c •
        (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv j) : L))
      calc
        (∑ i : Fin 8,
            (Submission.AmbientDominant.inverseCartan i j : ℂ) *
              (60 * (CartanMatrix.E₈ i k : ℂ))) =
            60 * ∑ i : Fin 8,
              (Submission.AmbientDominant.inverseCartan i j : ℂ) *
                (CartanMatrix.E₈ i k : ℂ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 60 * (if j = k then (1 : ℂ) else 0) := by
          rw [inverseCartan_mul_cartan]
    _ = (60 : ℂ) • (E8HighestWeight.e8Basis.h'
        (E8Complex.simpleEquiv k) : L) := by
      simp

theorem tensorToEnd_cartanTensor_cartan (x : H) :
    tensorToEnd B cartanTensor (x : L) = (60 : ℂ) • (x : L) := by
  let F : H →ₗ[ℂ] L :=
    (tensorToEnd B cartanTensor).comp H.subtype
  have hF : F = (60 : ℂ) • H.subtype := by
    apply LinearMap.ext_on
      (RootPairing.GeckConstruction.span_range_h'_eq_top E8Complex.simpleBase)
    rintro _ ⟨i, rfl⟩
    obtain ⟨k, rfl⟩ := E8Complex.simpleEquiv.surjective i
    change tensorToEnd B cartanTensor
        (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv k) : L) =
      (60 : ℂ) •
        (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv k) : L)
    exact tensorToEnd_cartanTensor_simple k
  have hx := LinearMap.congr_fun hF x
  change tensorToEnd B cartanTensor (x : L) = (60 : ℂ) • (x : L) at hx
  exact hx

theorem tensorToEnd_cartanTensor_root (a : E8RootSystem.Index) {x : L}
    (hx : x ∈ rootSpace H (rootWeight a)) :
    tensorToEnd B cartanTensor x = 0 := by
  have ha0 : (rootWeight a : H → ℂ) ≠ 0 := rootWeight_isNonZero a
  simp only [cartanTensor, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, tensorToEnd_tmul]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have hi :
      (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i) : L) ∈
        rootSpace H (0 : H → ℂ) := by
    rw [LieAlgebra.rootSpace_zero_eq ℂ L H]
    exact (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i)).property
  have hkill :=
    LieAlgebra.killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero
      ℂ L H hi hx (by simpa using ha0)
  rw [hkill, zero_smul, smul_zero]

end

end Submission.E8CasimirCartan
