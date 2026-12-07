import Submission.SingularModulus41DiagonalChunk09

namespace Submission.Helpers

open Complex Matrix Polynomial UpperHalfPlane
open scoped MatrixGroups Real

def chudnovskyCMGamma : SL(2, ℤ) :=
  ⟨!![(0 : ℤ), 1; -1, 1], by norm_num [Matrix.det_fin_two]⟩

lemma chudnovskyCMGamma_smul_tau :
    chudnovskyCMGamma • chudnovskyTau =
      chudnovskyScale41Inv • chudnovskyTau := by
  apply UpperHalfPlane.ext
  rw [chudnovskyScale41Inv_smul]
  change ((Matrix.SpecialLinearGroup.mapGL ℝ chudnovskyCMGamma •
    chudnovskyTau : ℍ) : ℂ) = _
  have hg00 : Matrix.SpecialLinearGroup.mapGL ℝ chudnovskyCMGamma 0 0 = 0 := by
    change (Int.castRingHom ℝ) (chudnovskyCMGamma 0 0) = 0
    norm_num [chudnovskyCMGamma]
  have hg01 : Matrix.SpecialLinearGroup.mapGL ℝ chudnovskyCMGamma 0 1 = 1 := by
    change (Int.castRingHom ℝ) (chudnovskyCMGamma 0 1) = 1
    norm_num [chudnovskyCMGamma]
  have hg10 : Matrix.SpecialLinearGroup.mapGL ℝ chudnovskyCMGamma 1 0 = -1 := by
    change (Int.castRingHom ℝ) (chudnovskyCMGamma 1 0) = -1
    norm_num [chudnovskyCMGamma]
  have hg11 : Matrix.SpecialLinearGroup.mapGL ℝ chudnovskyCMGamma 1 1 = 1 := by
    change (Int.castRingHom ℝ) (chudnovskyCMGamma 1 1) = 1
    norm_num [chudnovskyCMGamma]
  rw [UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom]
  rw [hg00, hg01, hg10, hg11]
  norm_num
  have h := chudnovskyTau_sq_sub
  have hne : (1 - (chudnovskyTau : ℂ)) ≠ 0 := by
    intro hzero
    have htau : (chudnovskyTau : ℂ) = 1 := by
      exact (sub_eq_zero.mp hzero).symm
    have him : 0 < (chudnovskyTau : ℂ).im := chudnovskyTau.im_pos
    rw [htau] at him
    norm_num at him
  have hmul : (chudnovskyTau : ℂ) * (1 - chudnovskyTau) = 41 := by
    linear_combination -h
  rw [show -(chudnovskyTau : ℂ) + 1 = 1 - chudnovskyTau by ring]
  rw [show (1 : ℂ) / 41 * chudnovskyTau = chudnovskyTau / 41 by ring]
  apply (eq_div_iff (by norm_num : (41 : ℂ) ≠ 0)).2
  rw [← hmul]
  calc
    (1 - (chudnovskyTau : ℂ))⁻¹ *
        ((chudnovskyTau : ℂ) * (1 - (chudnovskyTau : ℂ))) =
      (chudnovskyTau : ℂ) * ((1 - (chudnovskyTau : ℂ))⁻¹ *
        (1 - (chudnovskyTau : ℂ))) := by ring
    _ = (chudnovskyTau : ℂ) := by rw [inv_mul_cancel₀ hne]; ring

noncomputable def chudnovskyCMPoint : ℍ :=
  chudnovskyScale41Inv • chudnovskyTau

lemma chudnovskyJ1_CMPoint :
    chudnovskyJ1 chudnovskyCMPoint =
      chudnovskyJLevelOne chudnovskyTau := by
  rw [chudnovskyJ1_eq_levelOne, chudnovskyCMPoint,
    ← chudnovskyCMGamma_smul_tau]
  exact chudnovskyJLevelOne_smul chudnovskyCMGamma chudnovskyTau

lemma chudnovskyJ41_CMPoint :
    chudnovskyJ41 chudnovskyCMPoint =
      chudnovskyJLevelOne chudnovskyTau := by
  rw [chudnovskyJ41_eq_levelOne, chudnovskyCMPoint,
    chudnovskyScale41_smul_scale41Inv]

theorem phi41DenseDiagonal_coefficients :
    ∀ n : Fin 85,
      phi41DenseDiagonalCoefficient n =
        phi41ArrayGet phi41DiagonalCoeffs n := by
  intro n
  by_cases h00 : (n : Nat) < 9
  · exact phi41DenseDiagonal_coefficients_chunk00 n (by omega) h00
  by_cases h01 : (n : Nat) < 18
  · exact phi41DenseDiagonal_coefficients_chunk01 n (by omega) h01
  by_cases h02 : (n : Nat) < 27
  · exact phi41DenseDiagonal_coefficients_chunk02 n (by omega) h02
  by_cases h03 : (n : Nat) < 36
  · exact phi41DenseDiagonal_coefficients_chunk03 n (by omega) h03
  by_cases h04 : (n : Nat) < 45
  · exact phi41DenseDiagonal_coefficients_chunk04 n (by omega) h04
  by_cases h05 : (n : Nat) < 54
  · exact phi41DenseDiagonal_coefficients_chunk05 n (by omega) h05
  by_cases h06 : (n : Nat) < 63
  · exact phi41DenseDiagonal_coefficients_chunk06 n (by omega) h06
  by_cases h07 : (n : Nat) < 72
  · exact phi41DenseDiagonal_coefficients_chunk07 n (by omega) h07
  by_cases h08 : (n : Nat) < 81
  · exact phi41DenseDiagonal_coefficients_chunk08 n (by omega) h08
  exact phi41DenseDiagonal_coefficients_chunk09 n (by omega) (by omega)

lemma phi41DenseDiagonal_eq : phi41DenseDiagonal = phi41Diagonal := by
  ext n
  rw [coeff_phi41DenseDiagonal, phi41Diagonal,
    coeff_polynomialOfCoeffArray]
  by_cases hn : n < 85
  · exact phi41DenseDiagonal_coefficients ⟨n, hn⟩
  · have hn' : 85 ≤ n := by omega
    rw [show phi41ArrayGet phi41DiagonalCoeffs n = 0 by
      simp [phi41ArrayGet, show phi41DiagonalCoeffs.size ≤ n by
        norm_num [phi41DiagonalCoeffs]; omega]]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [ite_eq_right_iff]
    intro hij
    omega

lemma eval₂_phi41DenseDiagonal (x : ℂ) :
    Polynomial.eval₂ (Int.castRingHom ℂ) x phi41DenseDiagonal =
      phi41EvalDense x x := by
  simp [phi41DenseDiagonal, phi41EvalDense, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_monomial, pow_add]
  simp only [mul_assoc]

lemma phi41Diagonal_at_CM :
    Polynomial.eval₂ (Int.castRingHom ℂ)
        (chudnovskyJLevelOne chudnovskyTau) phi41Diagonal = 0 := by
  rw [← phi41DenseDiagonal_eq, eval₂_phi41DenseDiagonal]
  have h := phi41EvalDense_chudnovskyJ_eq_zero chudnovskyCMPoint
  rw [chudnovskyJ1_CMPoint, chudnovskyJ41_CMPoint] at h
  exact h

set_option maxHeartbeats 0 in
lemma phi41Factor_at_CM :
    (chudnovskyJLevelOne chudnovskyTau + (640320 : ℂ) ^ 3) ^ 2 *
        Polynomial.eval₂ (Int.castRingHom ℂ)
          (chudnovskyJLevelOne chudnovskyTau)
          phi41DiagonalQuotient = 0 := by
  have h := phi41Diagonal_at_CM
  rw [phi41Diagonal_factorization, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_sub,
    Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  norm_num at h ⊢
  exact h

end Submission.Helpers
