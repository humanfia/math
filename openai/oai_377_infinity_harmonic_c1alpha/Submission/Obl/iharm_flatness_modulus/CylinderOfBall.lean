import Submission.Obl.iharm_flatness_modulus.Assembly

namespace Submission.Obl.iharm_flatness_modulus

open Set Filter Topology

/-- A nonzero ball-linear fit restricts to every contained cylinder. -/
lemma cylinder_fit_of_ball_linear {n : ℕ} {U : EuclideanSpace ℝ (Fin n) → ℝ}
    {z P : EuclideanSpace ℝ (Fin n)} {r l : ℝ} (hr : 0 < r) (hl : 0 < l) (hl1 : l < 1)
    (hP : P ≠ 0)
    (hfit : ∀ Z ∈ Metric.closedBall z (2 * r),
      |U Z - U z - inner ℝ P (Z - z)| ≤ l * r) : FitCylinder U z r l := by
  let N : EuclideanSpace ℝ (Fin n) := ‖P‖⁻¹ • P
  have hnormP : 0 < ‖P‖ := norm_pos_iff.mpr hP
  have hN : ‖N‖ = 1 := by
    dsimp [N]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnormP)]
    exact inv_mul_cancel₀ hnormP.ne'
  refine ⟨N, ‖P‖, hN, hnormP, ?_⟩
  intro Z hlong htrans
  have hsqrt : Real.sqrt l ≤ 1 := by nlinarith [Real.sq_sqrt hl.le, Real.sqrt_nonneg l]
  have hdist : ‖Z - z‖ ≤ 2 * r := by
    calc
      ‖Z - z‖ = ‖inner ℝ N (Z - z) • N + (Z - z - inner ℝ N (Z - z) • N)‖ := by
        congr 1; abel
      _ ≤ ‖inner ℝ N (Z - z) • N‖ + ‖Z - z - inner ℝ N (Z - z) • N‖ := norm_add_le _ _
      _ = |inner ℝ N (Z - z)| + ‖Z - z - inner ℝ N (Z - z) • N‖ := by
        rw [norm_smul, Real.norm_eq_abs, hN, mul_one]
      _ ≤ r + Real.sqrt l * r := add_le_add hlong htrans
      _ ≤ 2 * r := by nlinarith
  have heq : ‖P‖ * inner ℝ N (Z - z) = inner ℝ P (Z - z) := by
    dsimp [N]
    rw [real_inner_smul_left]
    field_simp
  rw [heq]
  exact hfit Z (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hdist)

/-- Scaling a ball approximation back to physical variables and using the unit increment. -/
lemma cylinder_fit_of_rescaled_linear {n : ℕ} {U : EuclideanSpace ℝ (Fin n) → ℝ}
    {z P e : EuclideanSpace ℝ (Fin n)} {r τ l : ℝ}
    (hr : 0 < r) (he : ‖e‖ = 1) (hτ : τ < 1) (hτl : τ ≤ l)
    (hl : 0 < l) (hl1 : l < 1) (hinc : U (z + r • e) = U z + r)
    (hfit : ∀ H ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2,
      |(U (z + r • H) - U z) / r - inner ℝ P H| ≤ τ) : FitCylinder U z r l := by
  have hP : P ≠ 0 := by
    intro hP
    have h := hfit e (by simpa only [Metric.mem_closedBall, dist_zero_right, he] using
      (by norm_num : (1 : ℝ) ≤ 2))
    rw [hP, inner_zero_left, sub_zero, hinc] at h
    have heq : (U z + r - U z) / r = 1 := by field_simp; ring
    rw [heq, abs_one] at h
    linarith
  apply cylinder_fit_of_ball_linear hr hl hl1 hP
  intro Z hZ
  let H := r⁻¹ • (Z - z)
  have hH : H ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [H]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hZ' : ‖Z - z‖ ≤ 2 * r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hZ
    nlinarith [inv_pos.mpr hr, mul_inv_cancel₀ hr.ne']
  have hh := hfit H hH
  have hpoint : z + r • H = Z := by simp [H, smul_smul, hr.ne']
  have heq : (U (z + r • H) - U z) / r - inner ℝ P H =
      (U Z - U z - inner ℝ P (Z - z)) / r := by
    rw [hpoint]
    dsimp [H]
    rw [real_inner_smul_right]
    ring
  rw [heq, abs_div, abs_of_pos hr] at hh
  exact (div_le_iff₀ hr).mp (hh.trans hτl)

end Submission.Obl.iharm_flatness_modulus
