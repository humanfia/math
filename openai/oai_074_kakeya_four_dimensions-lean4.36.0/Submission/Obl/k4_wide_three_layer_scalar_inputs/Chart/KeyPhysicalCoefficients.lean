/- Adapted from this LOT tree o218, branch x0950, commit 5227dd4c,
Submission/Obl/k4_horizontal_endpoint_wide_return/Wide/KeyPhysicalCoefficients.lean. Original attribution, when present, is preserved below. -/

import Submission.Obl.k4_wide_three_layer_scalar_inputs.Chart.KeyTransverseExpansion
import Submission.Obl.k4_wide_three_layer_scalar_inputs.Chart.ChartReplacement
import Submission.Obl.k4_fixed_budget_quadratic_recovery.Coefficients

namespace Submission.Obl.k4_wide_three_layer_scalar_inputs
namespace KeyFrame

open MvPolynomial Submission.Obl.k4_fixed_budget_quadratic_recovery

/-- The physical quadratic coefficient in the transport estimate is the
original polynomial coefficient, even when the quadratic was recovered by
its evaluation identity. -/
theorem physical_square_coefficient (G : MvPolynomial (Fin 2) ℝ) (g : Fin 6 → ℝ)
    (hG : ∀ t Y : ℝ, eval ![t, Y] G = quadraticValue g t Y) :
    G.coeff (Finsupp.single (1 : Fin 2) 2) = g 5 := by
  rw [polynomial_eq_of_quadratic_values hG]
  simpa only [quadraticExponent, Matrix.cons_val, Matrix.cons_val_zero] using
    coeff_quadraticPolynomial g (5 : Fin 6)

/-- The direct physical quadratic expansion uses exactly the coefficient
whose chart transport is bounded by `ChartReplacement`. -/
theorem physical_transverse_expansion (F : CellFrame) (ha : F.a ≠ 0)
    (g : Fin 6 → ℝ) (τ Z U : ℝ) :
    let t := F.t₀ + F.q * τ
    let Y := baseY F t Z
    F.resid t Z (Y + F.q * F.g * U) (quadraticValue g t (Y + F.q * F.g * U)) =
      F.resid t Z Y (quadraticValue g t Y) +
        transverseLinear g F.c (F.L 3) F.a (F.q * F.g) t Z * U +
          (g 5 * (F.q * F.g) ^ 2 / F.a) * U ^ 2 := by
  dsimp only [CellFrame.resid, CellFrame.fit, transverseLinear, quadraticValue, baseY]
  field_simp
  <;> ring

/-- The normalized short-key coefficients and the physical derivative formula
are the same coefficients in the SAME original true-cell frame. -/
theorem physical_transverse_coefficients (F : CellFrame)
    (hq : F.q ≠ 0) (hg : F.g ≠ 0) (ha : F.a ≠ 0)
    (G : MvPolynomial (Fin 2) ℝ) (g r : Fin 6 → ℝ) (Zk Vk Yk : ℝ)
    (hG : ∀ t Y : ℝ, eval ![t, Y] G = quadraticValue g t Y)
    (hkey : ∀ τ y : ℝ,
      (eval ![F.t₀ + F.q * τ, keyY (F.q * F.g) F.q Yk Zk τ y] G -
        F.fit (F.t₀ + F.q * τ) (keyZ Zk Vk (F.t₀ + F.q * τ))
          (keyY (F.q * F.g) F.q Yk Zk τ y)) / F.a = quadraticValue r τ y)
    (τ Z : ℝ) :
    f1 r τ (beta F Zk Yk (F.t₀ + F.q * τ) Z) =
        transverseLinear g F.c (F.L 3) F.a (F.q * F.g) (F.t₀ + F.q * τ) Z ∧
      f2 r = g 5 * (F.q * F.g) ^ 2 / F.a := by
  have hpos := normalized_transverse_expansion F hq hg ha G r Zk Vk Yk hkey τ Z 1
  have hneg := normalized_transverse_expansion F hq hg ha G r Zk Vk Yk hkey τ Z (-1)
  have hpos' := physical_transverse_expansion F ha g τ Z 1
  have hneg' := physical_transverse_expansion F ha g τ Z (-1)
  dsimp only at hpos hneg hpos' hneg'
  simp_rw [hG] at hpos hneg
  norm_num only [one_pow, mul_one, mul_neg_one, neg_one_sq] at hpos hneg hpos' hneg'
  constructor <;> linarith

end KeyFrame
end Submission.Obl.k4_wide_three_layer_scalar_inputs
