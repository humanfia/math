import Submission.Obl.iharm_jensen_extremizing_sequence.SlopeTools
import Submission.Obl.iharm_jensen_extremizing_sequence.SlopeBounds

namespace Submission.Obl.iharm_jensen_extremizing_sequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma fits_error_nonneg {C0 : ℝ} {v : E × ℝ → ℝ} (hf : Fits C0 v) : 0 ≤ C0 := by
  obtain ⟨p, a, hp⟩ := hf 0 0 1 zero_lt_one
  simpa using hp 0 0 (by norm_num) (by norm_num)

lemma spatial_slope_second_difference {C0 : ℝ} {v : E × ℝ → ℝ}
    (hf : Fits C0 v) {p : ℝ → E}
    (hp : ∀ x t, v (x, t) = inner ℝ (p t) x + v (0, t)) (t ℓ : ℝ) :
    p (t + ℓ) + p (t - ℓ) - (2 : ℝ) • p t = 0 := by
  have hC := fits_error_nonneg hf
  let B := ‖p t‖ + C0
  have hB : 0 ≤ B := add_nonneg (norm_nonneg _) hC
  let R := (|ℓ| + 1) * (B + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  have htime : |ℓ| ≤ R := by dsimp [R]; nlinarith [abs_nonneg ℓ]
  have hmove : |ℓ| * B ≤ R := by dsimp [R]; nlinarith [abs_nonneg ℓ]
  let c := v (0, t + ℓ) + v (0, t - ℓ) - 2 * v (0, t)
  apply eq_zero_of_abs_inner_bounded _ (2 * C0 * R + |c|)
  intro X
  obtain ⟨P, a, hfit⟩ := hf X t R hR
  have hclose := slice_slope_bound_at_fit C0 v p hp hR hfit
  have hP : ‖P‖ ≤ B := by
    calc
      ‖P‖ = ‖p t - (p t - P)‖ := by congr 1; abel
      _ ≤ ‖p t‖ + ‖p t - P‖ := norm_sub_le _ _
      _ ≤ B := by dsimp [B]; linarith
  have hbox : ‖(0 : E) - ℓ • P‖ ≤ R := by
    simp only [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hP (abs_nonneg ℓ)).trans hmove
  have hbox' : ‖(0 : E) - (-ℓ) • P‖ ≤ R := by simpa using hbox
  have hplus := hfit 0 ℓ htime hbox
  have hminus := hfit 0 (-ℓ) (by simpa using htime) hbox'
  simp only [add_zero, inner_zero_right, sub_zero, ← sub_eq_add_neg] at hplus hminus
  have hsum : |v (X, t + ℓ) + v (X, t - ℓ) - 2 * v (X, t)| ≤ 2 * C0 * R := by
    calc
      _ = |(v (X, t + ℓ) - v (X, t) - (a - ‖P‖ ^ 2 / 2) * ℓ) +
          (v (X, t - ℓ) - v (X, t) - (a - ‖P‖ ^ 2 / 2) * (-ℓ))| := by congr 1; ring
      _ ≤ |v (X, t + ℓ) - v (X, t) - (a - ‖P‖ ^ 2 / 2) * ℓ| +
          |v (X, t - ℓ) - v (X, t) - (a - ‖P‖ ^ 2 / 2) * (-ℓ)| := abs_add_le _ _
      _ ≤ 2 * C0 * R := by linarith
  have he : v (X, t + ℓ) + v (X, t - ℓ) - 2 * v (X, t) =
      inner ℝ (p (t + ℓ) + p (t - ℓ) - (2 : ℝ) • p t) X + c := by
    rw [hp X (t + ℓ), hp X (t - ℓ), hp X t]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
    dsimp [c]
    ring
  rw [he] at hsum
  calc
    _ = |(inner ℝ (p (t + ℓ) + p (t - ℓ) - (2 : ℝ) • p t) X + c) - c| := by
      congr 1; ring
    _ ≤ |inner ℝ (p (t + ℓ) + p (t - ℓ) - (2 : ℝ) • p t) X + c| + |c| := abs_sub _ _
    _ ≤ 2 * C0 * R + |c| := by linarith

lemma spatial_slope_midpoint {C0 : ℝ} {v : E × ℝ → ℝ}
    (hf : Fits C0 v) {p : ℝ → E}
    (hp : ∀ x t, v (x, t) = inner ℝ (p t) x + v (0, t)) (s t : ℝ) :
    p (midpoint ℝ s t) = midpoint ℝ (p s) (p t) := by
  have he := spatial_slope_second_difference hf hp ((s + t) / 2) ((s - t) / 2)
  rw [show (s + t) / 2 + (s - t) / 2 = s by ring,
    show (s + t) / 2 - (s - t) / 2 = t by ring] at he
  have he' := sub_eq_zero.mp he
  have hmid : midpoint ℝ s t = (s + t) / 2 := by
    simp [midpoint_eq_smul_add, div_eq_mul_inv, mul_comm]
  rw [hmid, midpoint_eq_smul_add, he', smul_smul]
  norm_num

end Submission.Obl.iharm_jensen_extremizing_sequence
