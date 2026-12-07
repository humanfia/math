import Mathlib
import ChallengeDeps

open Filter Set Topology

namespace Submission.Obl.iharm_rescaled_limit_equation

/-- The explicit orthonormal identity controls the physical norm on a product ball. -/
lemma normalized_norm_bound {m : ℕ}
    (Q : (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (hQ : ∀ x t, ‖Q (x, t)‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2)
    {a K : ℝ} (_ha : 0 ≤ a) (ha1 : a ≤ 1) (hK : 0 ≤ K)
    {w : EuclideanSpace ℝ (Fin m) × ℝ} (hw : ‖w‖ ≤ K) :
    ‖Q (Real.sqrt a • w.1, w.2)‖ ≤ 2 * K := by
  have hx : ‖w.1‖ ≤ K := (norm_fst_le w).trans hw
  have ht : |w.2| ≤ K := by simpa only [Real.norm_eq_abs] using (norm_snd_le w).trans hw
  have hs : Real.sqrt a ≤ 1 := by
    exact (Real.sqrt_le_one).mpr ha1
  have hxs : ‖Real.sqrt a • w.1‖ ≤ K := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg a)]
    calc
      Real.sqrt a * ‖w.1‖ ≤ 1 * K := mul_le_mul hs hx (norm_nonneg _) (by norm_num)
      _ = K := one_mul _
  have hsq := hQ (Real.sqrt a • w.1) w.2
  have ht2 : w.2 ^ 2 ≤ K ^ 2 := by nlinarith [sq_abs w.2, abs_nonneg w.2]
  have hx2 : ‖Real.sqrt a • w.1‖ ^ 2 ≤ K ^ 2 := by
    nlinarith [norm_nonneg (Real.sqrt a • w.1)]
  nlinarith [norm_nonneg (Q (Real.sqrt a • w.1, w.2))]

/-- Every fixed normalized ball eventually maps into the physical equation domain. -/
lemma eventual_domain {m : ℕ}
    (z : ℕ → EuclideanSpace ℝ (Fin (m + 1))) (r a : ℕ → ℝ)
    (Q : ℕ → (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (hz : ∀ i, ‖z i‖ < 3 / 4) (hr : ∀ i, 0 < r i) (ha : ∀ i, 0 < a i)
    (hsmall : Tendsto (fun i => r i / (3 / 4 - ‖z i‖)) atTop (𝓝 0))
    (halim : Tendsto a atTop (𝓝 0))
    (hQ : ∀ i x t, ‖Q i (x, t)‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2)
    {K : ℝ} (hK : 0 < K) :
    ∀ᶠ i in atTop, ∀ w : EuclideanSpace ℝ (Fin m) × ℝ, ‖w‖ ≤ K →
      z i + r i • Q i (Real.sqrt (a i) • w.1, w.2) ∈ Metric.ball 0 1 := by
  have hratio := hsmall.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (2 * K)⁻¹))
  have ha1 := halim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hratio, ha1] with i hi hai w hw
  have hgap : 0 < 3 / 4 - ‖z i‖ := sub_pos.mpr (hz i)
  have hri : r i * (2 * K) < 3 / 4 - ‖z i‖ := by
    have h := (div_lt_iff₀ hgap).mp hi
    rw [inv_mul_eq_div] at h
    exact (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mp h
  have hnorm := normalized_norm_bound (Q i) (hQ i) (ha i).le hai.le hK.le hw
  rw [Metric.mem_ball, dist_zero_right]
  calc
    ‖z i + r i • Q i (Real.sqrt (a i) • w.1, w.2)‖ ≤
        ‖z i‖ + ‖r i • Q i (Real.sqrt (a i) • w.1, w.2)‖ := norm_add_le _ _
    _ = ‖z i‖ + r i * ‖Q i (Real.sqrt (a i) • w.1, w.2)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr i)]
    _ ≤ ‖z i‖ + r i * (2 * K) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm (hr i).le)
    _ < 1 := by linarith

/-- The normalization identity transfers continuity from the physical domain. -/
lemma normalized_continuousOn {m : ℕ}
    (U : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (m + 1))) (r a c : ℝ)
    (Q : (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (v : EuclideanSpace ℝ (Fin m) × ℝ → ℝ)
    (hU : ContinuousOn U (Metric.ball 0 1))
    (hr : 0 < r) (ha : 0 < a) (hc : 0 < c)
    (hv : ∀ x t, U (z + r • Q (Real.sqrt a • x, t)) =
      U z + r * c * (t + a * v (x, t)))
    (Ω : Set (EuclideanSpace ℝ (Fin m) × ℝ))
    (hΩ : ∀ w ∈ Ω, z + r • Q (Real.sqrt a • w.1, w.2) ∈ Metric.ball 0 1) :
    ContinuousOn v Ω := by
  have hA : Continuous (fun w : EuclideanSpace ℝ (Fin m) × ℝ =>
      z + r • Q (Real.sqrt a • w.1, w.2)) := by fun_prop
  have hform : v = fun w => ((U (z + r • Q (Real.sqrt a • w.1, w.2)) - U z) /
      (r * c) - w.2) / a := by
    funext w
    rw [hv w.1 w.2]
    field_simp [hr.ne', hc.ne', ha.ne']
    ring
  rw [hform]
  exact (((hU.comp hA.continuousOn hΩ).sub continuousOn_const).div_const (r * c) |>.sub
    continuous_snd.continuousOn).div_const a

end Submission.Obl.iharm_rescaled_limit_equation
