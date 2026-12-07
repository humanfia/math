-- Adapted from this LOT tree, o047/x0095 at 8e8414f, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/Gaussian.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/Gaussian.lean.
import Mathlib
import LeanPool.NavierStokesAndEuler.NavierStokes.R3.HeatKernelCancellation

/-! # The Gaussian column in coordinates normalized at its center -/

namespace Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry

open MeasureTheory NavierStokesR3.Comparison
open scoped RealInnerProductSpace

noncomputable section

abbrev HeatSpace := EuclideanSpace ℝ (Fin 3)

theorem gaussian_integral {t : ℝ} (ht : 0 < t) :
    ∫ x : HeatSpace, heatKernel t x = 1 := by
  unfold heatKernel
  rw [integral_const_mul]
  simp_rw [show ∀ (x : HeatSpace), -‖x‖^2/(4*t) = -(4*t)⁻¹ * ‖x‖^2 by intro x; ring]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  rw [finrank_euclideanSpace]
  norm_num only [Fintype.card_fin, Nat.cast_ofNat, div_inv_eq_mul]
  rw [show Real.pi*(4*t) = 4*Real.pi*t by ring, Real.rpow_neg (by positivity)]
  exact inv_mul_cancel₀ (by positivity)

theorem gaussian_sq_integral {t : ℝ} (ht : 0 < t) :
    ∫ x : HeatSpace, (heatKernel t x)^2 = (8*Real.pi*t)^(-(3/2 : ℝ)) := by
  have he (x : HeatSpace) : (heatKernel t x)^2 =
      ((4*Real.pi*t)^(-(3/2 : ℝ)))^2 * Real.exp (-(2*t)⁻¹ * ‖x‖^2) := by
    unfold heatKernel
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    finrank_euclideanSpace]
  norm_num only [Fintype.card_fin, Nat.cast_ofNat, div_inv_eq_mul]
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  have h₁ : 0 < 4*Real.pi*t := by positivity
  have h₂ : 0 < 8*Real.pi*t := by positivity
  field_simp
  rw [sq, ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow h₁.le h₁.le]
  congr 1
  ring

/-- An extra Gaussian of twice the variance absorbs any fixed spatial
polynomial, with the corresponding power of the parabolic scale. -/
theorem gaussian_polynomial_envelope (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 0 < t → ∀ x : HeatSpace,
      ‖x‖^n * heatKernel t x ≤ C * (Real.sqrt t)^n * heatKernel (2*t) x := by
  let B : ℝ := 1 + 8^n * n.factorial
  have hB : 0 < B := by dsimp [B]; positivity
  have bound {z : ℝ} (hz : 0 ≤ z) : z^n ≤ B * Real.exp (z^2/8) := by
    have he : 1 ≤ Real.exp (z^2/8) := Real.one_le_exp (by positivity)
    by_cases hz₁ : z ≤ 1
    · calc
        z^n ≤ 1 := pow_le_one₀ hz hz₁
        _ ≤ B * Real.exp (z^2/8) := by
          have : 1 ≤ B := le_add_of_nonneg_right (by positivity)
          simpa using mul_le_mul this he zero_le_one hB.le
    · have hz₂ : z ≤ z^2 := by nlinarith
      have hp := Real.pow_div_factorial_le_exp (z^2/8) (by positivity) n
      have hfac : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      have hp' := (div_le_iff₀ hfac).mp hp
      calc
        z^n ≤ (z^2)^n := pow_le_pow_left₀ hz hz₂ n
        _ = 8^n * (z^2/8)^n := by rw [← mul_pow]; congr 1; ring
        _ ≤ 8^n * (Real.exp (z^2/8) * n.factorial) := by gcongr
        _ ≤ B * Real.exp (z^2/8) := by dsimp [B]; nlinarith [Real.exp_pos (z^2/8)]
  refine ⟨B * 2^(3/2 : ℝ), by positivity, ?_⟩
  intro t ht x
  let z := ‖x‖/Real.sqrt t
  have hs := Real.sqrt_pos.2 ht
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz₂ : z^2/8 = ‖x‖^2/(8*t) := by
    dsimp [z]
    rw [div_pow, Real.sq_sqrt ht.le]
    ring
  have hr : ‖x‖^n ≤ (Real.sqrt t)^n * (B * Real.exp (‖x‖^2/(8*t))) := by
    have hh := mul_le_mul_of_nonneg_left (bound hz) (pow_nonneg hs.le n)
    rw [hz₂, ← mul_pow, show Real.sqrt t*z = ‖x‖ by dsimp [z]; field_simp] at hh
    exact hh
  calc
    ‖x‖^n * heatKernel t x ≤
      ((Real.sqrt t)^n * (B * Real.exp (‖x‖^2/(8*t)))) * heatKernel t x :=
        mul_le_mul_of_nonneg_right hr (heatKernel_nonneg ht.le x)
    _ = B * 2^(3/2 : ℝ) * (Real.sqrt t)^n * heatKernel (2*t) x := by
      unfold heatKernel
      rw [show 4*Real.pi*(2*t) = 2*(4*Real.pi*t) by ring,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ 4*Real.pi*t),
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      have hprod : Real.exp (‖x‖^2/(8*t)) * Real.exp (-‖x‖^2/(4*t)) =
          Real.exp (-‖x‖^2/(4*(2*t))) := by rw [← Real.exp_add]; congr 1; ring
      rw [← hprod]
      have h : (2:ℝ)^(3/2 : ℝ) ≠ 0 := by positivity
      field_simp


end
end Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry
