import Mathlib

set_option autoImplicit false

namespace Submission.Obl.iharm_bad_fit_nonaffine_limit

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The stated orthonormal coordinate identity also preserves real inner products. -/
theorem inner_coordinates (Q : (E × ℝ) ≃L[ℝ] F)
    (hQ : ∀ x t, ‖Q (x, t)‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2)
    (x y : E) (t u : ℝ) :
    inner ℝ (Q (x, t)) (Q (y, u)) = inner ℝ x y + t * u := by
  have hsub : Q (x - y, t - u) = Q (x, t) - Q (y, u) := by
    rw [← map_sub]
    rfl
  have h := hQ (x - y) (t - u)
  rw [hsub, norm_sub_sq_real, norm_sub_sq_real, hQ x t, hQ y u] at h
  nlinarith only [h]

/-- Each coordinate is controlled by the Euclidean norm in the target. -/
theorem coordinate_norm_le (Q : (E × ℝ) ≃L[ℝ] F)
    (hQ : ∀ x t, ‖Q (x, t)‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2)
    (x : E) (t : ℝ) : ‖x‖ ≤ ‖Q (x, t)‖ ∧ |t| ≤ ‖Q (x, t)‖ := by
  have h := hQ x t
  constructor
  · nlinarith only [h, sq_nonneg t, norm_nonneg x, norm_nonneg (Q (x, t))]
  · nlinarith only [h, sq_nonneg ‖x‖, sq_abs t, abs_nonneg t,
      norm_nonneg (Q (x, t))]

/-- A thin cylinder along the slope associated with an affine normalized function
stays in a fixed box in the normalized coordinates. -/
theorem cylinder_box (Q : (E × ℝ) ≃L[ℝ] F)
    (hQ : ∀ x t, ‖Q (x, t)‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2)
    (p x : E) (q t l r α : ℝ) (hl : 0 < l) (hl1 : l ≤ 1) (hr : 0 < r)
    (hq : |l * q| ≤ 1 / 2) (hα : |α| ≤ r)
    (htrans : ‖r • Q (Real.sqrt l • x, t) -
      α • (‖Q (Real.sqrt l • p, 1 + l * q)‖⁻¹ •
        Q (Real.sqrt l • p, 1 + l * q))‖ ≤ Real.sqrt l * r) :
    ‖x‖ ≤ 2 * ‖p‖ + 1 ∧ |t| ≤ 4 := by
  let V := Q (Real.sqrt l • p, 1 + l * q)
  have hA := (abs_le.mp hq)
  have hV : 1 / 2 ≤ ‖V‖ := by
    have h := (coordinate_norm_le Q hQ (Real.sqrt l • p) (1 + l * q)).2
    change |1 + l * q| ≤ ‖V‖ at h
    linarith [le_abs_self (1 + l * q)]
  have hVpos : 0 < ‖V‖ := by linarith
  have hinv : ‖V‖⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hVpos).2
    linarith
  let b := α / r * ‖V‖⁻¹
  have hb : |b| ≤ 2 := by
    have hdiv : |α / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr, div_le_one hr]
      exact hα
    calc
      |b| = |α / r| * ‖V‖⁻¹ := by
        dsimp [b]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hVpos)]
      _ ≤ 1 * 2 := mul_le_mul hdiv hinv (inv_nonneg.mpr hVpos.le) (by norm_num)
      _ = 2 := by norm_num
  have hbr : r * b = α * ‖V‖⁻¹ := by
    dsimp [b]
    field_simp
  have hdecomp : r • Q (Real.sqrt l • (x - b • p), t - b * (1 + l * q)) =
      r • Q (Real.sqrt l • x, t) - α • (‖V‖⁻¹ • V) := by
    have heq : (Real.sqrt l • (x - b • p), t - b * (1 + l * q)) =
        (Real.sqrt l • x, t) - b • (Real.sqrt l • p, 1 + l * q) := by
      ext <;> simp [smul_sub, smul_smul, mul_comm]
    rw [heq, map_sub, map_smul, smul_sub, smul_smul, hbr, mul_smul, smul_smul]
  have hsmall : ‖Q (Real.sqrt l • (x - b • p), t - b * (1 + l * q))‖ ≤
      Real.sqrt l := by
    have hh := htrans
    change ‖r • Q (Real.sqrt l • x, t) - α • (‖V‖⁻¹ • V)‖ ≤ _ at hh
    rw [← hdecomp, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hh
    nlinarith only [hh, hr]
  have hcoord := coordinate_norm_le Q hQ
    (Real.sqrt l • (x - b • p)) (t - b * (1 + l * q))
  have hsqrt : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  have hx : ‖x - b • p‖ ≤ 1 := by
    have hh := hcoord.1.trans hsmall
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsqrt] at hh
    nlinarith only [hh, hsqrt]
  have ht : |t - b * (1 + l * q)| ≤ 1 := by
    exact hcoord.2.trans (hsmall.trans ((Real.sqrt_le_one).2 hl1))
  constructor
  · calc
      ‖x‖ ≤ ‖x - b • p‖ + ‖b • p‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x - b • p) (b • p)
      _ ≤ 1 + 2 * ‖p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add hx (mul_le_mul_of_nonneg_right hb (norm_nonneg p))
      _ = 2 * ‖p‖ + 1 := by ring
  · have hAb : |1 + l * q| ≤ 3 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    calc
      |t| ≤ |t - b * (1 + l * q)| + |b * (1 + l * q)| := by
        simpa only [sub_add_cancel] using abs_add_le (t - b * (1 + l * q)) (b * (1 + l * q))
      _ ≤ 1 + 2 * (3 / 2) := by
        rw [abs_mul]
        exact add_le_add ht (mul_le_mul hb hAb (abs_nonneg _) (by norm_num))
      _ = 4 := by norm_num

end Submission.Obl.iharm_bad_fit_nonaffine_limit
