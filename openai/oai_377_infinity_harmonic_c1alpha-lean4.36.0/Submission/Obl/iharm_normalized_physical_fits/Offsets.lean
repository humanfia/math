import Submission.Lib.IHarmRescaling
import Submission.Obl.iharm_normalized_physical_fits.Geometry
import Submission.Lib.IHarmRescaling.Frame

namespace Submission.Obl.iharm_normalized_physical_fits

open Submission.Lib.IHarmRescaling

open Submission.Lib.IHarmRescaling

/-- A fixed normalized box has small transverse displacement from a nearby unit axis. -/
lemma frame_cylinder_offsets {m : ℕ} (O : OrthoFrame m)
    {N : EuclideanSpace ℝ (Fin (m + 1))} {μ θ K D : ℝ}
    (hN : ‖N‖ = 1) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hμθ : μ ≤ θ)
    (hK : 0 ≤ K) (hdir : ‖O.map (0, 1) - N‖ ≤ D * θ)
    (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) (hx : ‖x‖ ≤ K) (ht : |t| ≤ K) :
    |inner ℝ N (O.map (μ • x, t))| ≤ 2 * K ∧
      ‖O.map (μ • x, t) - inner ℝ N (O.map (μ • x, t)) • N‖ ≤ K * (1 + D) * θ := by
  have hnorm : ‖O.map (μ • x, t)‖ ≤ 2 * K := by
    have h := O.norm_le (μ • x, t)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ] at h
    have hm : μ * ‖x‖ ≤ K := by
      calc
        μ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hμ1 (norm_nonneg _)
        _ ≤ K := by simpa using hx
    linarith
  constructor
  · have h := abs_real_inner_le_norm N (O.map (μ • x, t))
    rw [hN, one_mul] at h
    exact h.trans hnorm
  · have heq : O.map (μ • x, t) - t • N =
        O.map (μ • x, 0) + t • (O.map (0, 1) - N) := by
      have h := O.transverse (μ • x, t)
      simp only at h
      rw [smul_sub, ← h]
      abel
    calc
      ‖O.map (μ • x, t) - inner ℝ N (O.map (μ • x, t)) • N‖ ≤
          ‖O.map (μ • x, t) - t • N‖ := norm_perp_le_sub_axis hN t
      _ = ‖O.map (μ • x, 0) + t • (O.map (0, 1) - N)‖ := by rw [heq]
      _ ≤ ‖O.map (μ • x, 0)‖ + ‖t • (O.map (0, 1) - N)‖ := norm_add_le _ _
      _ = μ * ‖x‖ + |t| * ‖O.map (0, 1) - N‖ := by
        rw [O.norm_horizontal, norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hμ]
      _ ≤ θ * K + K * (D * θ) :=
        add_le_add (mul_le_mul hμθ hx (norm_nonneg _) (hμ.trans hμθ))
          (mul_le_mul ht hdir (norm_nonneg _) hK)
      _ = K * (1 + D) * θ := by ring

/-- Sufficiently large dyadic cylinders enclose a fixed normalized box with quarter margins. -/
lemma frame_quarter_offsets {m : ℕ} (O : OrthoFrame m)
    {N : EuclideanSpace ℝ (Fin (m + 1))} {μ θ K D R r : ℝ}
    (hN : ‖N‖ = 1) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hμθ : μ ≤ θ)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hdir : ‖O.map (0, 1) - N‖ ≤ D * θ)
    (hRa : 8 * K ≤ R) (hRt : 4 * K * (1 + D) ≤ R)
    (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) (hx : ‖x‖ ≤ K) (ht : |t| ≤ K) :
    |inner ℝ N (r • O.map (μ • x, t))| ≤ R * r / 4 ∧
      ‖r • O.map (μ • x, t) - inner ℝ N (r • O.map (μ • x, t)) • N‖ ≤
        θ * (R * r) / 4 := by
  have h := frame_cylinder_offsets O hN hμ hμ1 hμθ hK hdir x t hx ht
  constructor
  · rw [inner_smul_right, abs_mul, abs_of_nonneg hr]
    have hh := mul_le_mul_of_nonneg_left h.1 hr
    have hR := mul_le_mul_of_nonneg_right hRa hr
    nlinarith
  · have heq : r • O.map (μ • x, t) - inner ℝ N (r • O.map (μ • x, t)) • N =
        r • (O.map (μ • x, t) - inner ℝ N (O.map (μ • x, t)) • N) := by
      rw [inner_smul_right, smul_sub, smul_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    have hh := mul_le_mul_of_nonneg_left h.2 hr
    have hR := mul_le_mul_of_nonneg_right hRt (mul_nonneg (hμ.trans hμθ) hr)
    nlinarith

end Submission.Obl.iharm_normalized_physical_fits
