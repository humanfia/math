import Submission.Lib.IHarmRescaling
import Submission.Lib.IHarmRescaling.Rescaling

namespace Submission.Obl.iharm_normalized_physical_fits

open Submission.Lib.IHarmRescaling

open Submission.Lib.IHarmRescaling

/-- Direction and length comparison give bounds on the two normalized coefficients. -/
lemma normalized_coefficients_bound {m : ℕ} (O : OrthoFrame m)
    {N : EuclideanSpace ℝ (Fin (m + 1))} {c c₀ η A B b : ℝ}
    (hN : ‖N‖ = 1) (hc : 0 ≤ c) (hc₀ : 1 / 2 ≤ c₀) (hcb : c ≤ b)
    (hη : 0 < η) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hdir : ‖N - O.map (0, 1)‖ ≤ A * Real.sqrt η)
    (hlen : |c - c₀| ≤ B * η) :
    ‖normalizedP O c₀ η (c • N)‖ ≤ 2 * b * A ∧
      |normalizedQ O c₀ η (c • N)| ≤ 2 * B + b * A ^ 2 := by
  have hc₀pos : 0 < c₀ := by linarith
  have hb : 0 ≤ b := hc.trans hcb
  have hs : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
  have hden : 0 < c₀ * Real.sqrt η := mul_pos hc₀pos hs
  let W := O.map.symm N
  have hx : ‖W.1‖ ≤ A * Real.sqrt η := by
    have h := O.norm_fst_le (O.map.symm (N - O.map (0, 1)))
    simp only [O.map.apply_symm_apply] at h
    have h' : ‖W.1‖ ≤ ‖N - O.map (0, 1)‖ := by simpa [map_sub, W] using h
    exact h'.trans hdir
  have hd : ‖N - O.map (0, 1)‖ ^ 2 = 2 - 2 * W.2 := by
    rw [norm_sub_sq_real, hN, O.norm_axis]
    have h := O.inner_axis (O.map.symm N)
    rw [O.map.apply_symm_apply] at h
    have ht : inner ℝ N (O.map (0, 1)) = W.2 := by
      calc
        inner ℝ N (O.map (0, 1)) = inner ℝ (O.map (0, 1)) N := real_inner_comm _ _
        _ = W.2 := h
    rw [ht]
    ring
  have hdsq : ‖N - O.map (0, 1)‖ ^ 2 ≤ A ^ 2 * η := by
    have hsq := sq_le_sq₀ (norm_nonneg (N - O.map (0, 1)))
      (mul_nonneg hA hs.le) |>.2 hdir
    nlinarith [Real.sq_sqrt hη.le]
  have hlong : |W.2 - 1| ≤ A ^ 2 * η / 2 := by
    have ht : W.2 ≤ 1 := by nlinarith [sq_nonneg ‖N - O.map (0, 1)‖]
    rw [abs_of_nonpos (by linarith : W.2 - 1 ≤ 0)]
    nlinarith
  have hP : ‖normalizedP O c₀ η (c • N)‖ = c * ‖W.1‖ / (c₀ * Real.sqrt η) := by
    simp [normalizedP, map_smul, norm_smul, abs_of_pos hden, abs_of_pos hc₀pos, abs_of_pos hs,
      abs_of_nonneg hc, W, div_eq_mul_inv]
    <;> ring
  have hQ : normalizedQ O c₀ η (c • N) = (c * W.2 - c₀) / (c₀ * η) := by
    simp only [normalizedQ, map_smul, Prod.smul_snd, smul_eq_mul]
    dsimp [W]
    field_simp
    <;> ring
  constructor
  · rw [hP, div_le_iff₀ hden]
    calc
      c * ‖W.1‖ ≤ b * (A * Real.sqrt η) := mul_le_mul hcb hx (norm_nonneg _) hb
      _ ≤ 2 * b * A * (c₀ * Real.sqrt η) := by
        have h := mul_le_mul_of_nonneg_right hc₀ (mul_nonneg (mul_nonneg hb hA) hs.le)
        nlinarith
  · rw [hQ, abs_div, abs_of_pos (mul_pos hc₀pos hη),
      div_le_iff₀ (mul_pos hc₀pos hη)]
    have hnum : |c * W.2 - c₀| ≤ (B + b * A ^ 2 / 2) * η := by
      calc
        |c * W.2 - c₀| = |(c - c₀) + c * (W.2 - 1)| := by congr 1; ring
        _ ≤ |c - c₀| + |c * (W.2 - 1)| := abs_add_le _ _
        _ = |c - c₀| + c * |W.2 - 1| := by rw [abs_mul, abs_of_nonneg hc]
        _ ≤ B * η + b * (A ^ 2 * η / 2) :=
          add_le_add hlen (mul_le_mul hcb hlong (abs_nonneg _) hb)
        _ = (B + b * A ^ 2 / 2) * η := by ring
    apply hnum.trans
    have h := mul_le_mul_of_nonneg_right hc₀
      (mul_nonneg (by positivity : 0 ≤ 2 * B + b * A ^ 2) hη.le)
    nlinarith

end Submission.Obl.iharm_normalized_physical_fits
