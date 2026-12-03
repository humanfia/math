import Mathlib

/-!
Scalar estimates used after finite packet synthesis. A uniform pairing
error is cubed and summed, and the half loss in the model estimate is
absorbed into the loss in the original estimate.
-/

namespace Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates

open Finset
open scoped BigOperators ENNReal

/-- The cubic triangle inequality, with a supplied error bound. -/
theorem norm_cube_le_four_of_sub_le {u v : ℂ} {e : ℝ} (he : 0 ≤ e)
    (h : ‖u - v‖ ≤ e) : ‖u‖ ^ 3 ≤ 4 * ‖v‖ ^ 3 + 4 * e ^ 3 := by
  have hu : ‖u‖ ≤ ‖v‖ + e := by
    calc
      ‖u‖ = ‖u - v + v‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ ‖v‖ + e := by linarith
  calc
    ‖u‖ ^ 3 ≤ (‖v‖ + e) ^ 3 := pow_le_pow_left₀ (norm_nonneg u) hu 3
    _ ≤ 4 * ‖v‖ ^ 3 + 4 * e ^ 3 := by
      nlinarith [mul_nonneg (add_nonneg (norm_nonneg v) he) (sq_nonneg (‖v‖ - e))]

/-- Uniform pairing errors accumulate according to the number of sites. -/
theorem sum_norm_cube_le_of_uniform_error {ι : Type*} (s : Finset ι) (u v : ι → ℂ)
    {e : ℝ} (he : 0 ≤ e) (h : ∀ i ∈ s, ‖u i - v i‖ ≤ e) :
    (∑ i ∈ s, ‖u i‖ ^ 3) ≤
      4 * (∑ i ∈ s, ‖v i‖ ^ 3) + 4 * (s.card : ℝ) * e ^ 3 := by
  calc
    _ ≤ ∑ i ∈ s, (4 * ‖v i‖ ^ 3 + 4 * e ^ 3) :=
      sum_le_sum (fun i hi => norm_cube_le_four_of_sub_le he (h i hi))
    _ = _ := by simp [sum_add_distrib, mul_sum]; ring

/-- A quadratic frequency decay in each pairing more than compensates
for the cubic number of separated endpoint sites. -/
theorem cardinal_mul_error_cube_le {q K E F lam : ℝ}
    (hK : 0 ≤ K) (hE : 0 ≤ E) (hF : 0 ≤ F) (hlam : 1 ≤ lam)
    (hcount : q ≤ K * lam ^ 3) :
    q * (E * lam⁻¹ ^ 2 * F) ^ 3 ≤ K * E ^ 3 * F ^ 3 := by
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  calc
    _ ≤ (K * lam ^ 3) * (E * lam⁻¹ ^ 2 * F) ^ 3 :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = (K * E ^ 3 * F ^ 3) * lam⁻¹ ^ 3 := by
      field_simp
    _ ≤ (K * E ^ 3 * F ^ 3) * 1 := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_one₀ (inv_nonneg.mpr hlam0.le) (inv_le_one_of_one_le₀ hlam))
        (by positivity)
    _ = _ := mul_one _

/-- The real norm consequence of the extended norm option. -/
theorem toReal_cube_le_of_le_ofReal {x : ℝ≥0∞} {B s : ℝ}
    (hB : 0 ≤ B) (hs : 0 ≤ s) (h : x ^ 3 ≤ ENNReal.ofReal (B * s)) :
    x.toReal ^ 3 ≤ B * s := by
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal (mul_nonneg hB hs)] using ht

/-- A model estimate with half the requested loss and a uniform scalar
error gives the required dependence on its constant. -/
theorem moment_absorb_half_loss {lam δ s Cm E : ℝ}
    (hlam : 1 ≤ lam) (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hCm : 0 ≤ Cm) (hE : 0 ≤ E) :
    4 * (Cm * lam ^ (δ / 2) * s) + E * s ≤
      (4 + E) * (Cm + 1) * lam ^ δ * s := by
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hhalf : lam ^ (δ / 2) ≤ lam ^ δ :=
    Real.rpow_le_rpow_of_exponent_le hlam (by linarith)
  have hone : 1 ≤ lam ^ δ := Real.one_le_rpow hlam hδ
  calc
    _ ≤ 4 * (Cm * lam ^ δ * s) + E * (lam ^ δ * s) := by
      gcongr
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hone hs
    _ = (4 * Cm + E) * lam ^ δ * s := by ring
    _ ≤ (4 + E) * (Cm + 1) * lam ^ δ * s := by
      gcongr
      nlinarith [mul_nonneg hE hCm]

end Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates
