import Submission.Obl.iharm_jensen_extremizing_sequence.Definitions
import Submission.Obl.iharm_fit_compactness.Basic

namespace Submission.Obl.iharm_jensen_extremizing_sequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma slice_slope_bound_at_fit (C0 : ℝ) (v : E × ℝ → ℝ)
    (P : ℝ → E) (he : ∀ x t, v (x,t) = inner ℝ (P t) x + v (0,t))
    {x : E} {t R : ℝ} {q : E} {a : ℝ} (hR : 0 < R)
    (hf : Submission.Obl.iharm_fit_compactness.Fit C0 v x t R q a) :
    ‖P t - q‖ ≤ C0 := by
  apply Submission.Obl.iharm_fit_compactness.norm_le_of_abs_inner_le hR
  intro u hu
  have hh := hf.horizontal hR.le hu
  convert hh using 1
  rw [he (x + u) t, he x t, inner_add_right, inner_sub_left]
  congr 1
  ring

lemma slice_slope_bound_at_offset (C0 : ℝ) (v : E × ℝ → ℝ)
    (P : ℝ → E) (he : ∀ x t, v (x,t) = inner ℝ (P t) x + v (0,t))
    {x : E} {t R : ℝ} {q : E} {a : ℝ} (hR : 0 < R)
    (hf : Submission.Obl.iharm_fit_compactness.Fit C0 v x t R q a)
    (s : ℝ) (hs : |s| ≤ R) : ‖P (t+s) - q‖ ≤ C0 := by
  apply Submission.Obl.iharm_fit_compactness.norm_le_of_abs_inner_le hR
  intro u hu
  have hh1 := hf (s • q + u) s hs (by simpa using hu)
  have hh2 := hf (s • q - u) s hs (by simpa using hu)
  rw [he (x + (s • q + u)) (t+s), he x t] at hh1
  rw [he (x + (s • q - u)) (t+s), he x t] at hh2
  have h := (abs_sub _ _).trans (add_le_add hh1 hh2)
  have heq :
      (inner ℝ (P (t+s)) (x + (s • q + u)) + v (0,t+s) -
        (inner ℝ (P t) x + v (0,t)) - inner ℝ q (s • q + u) -
        (a - ‖q‖ ^ 2 / 2) * s) -
      (inner ℝ (P (t+s)) (x + (s • q - u)) + v (0,t+s) -
        (inner ℝ (P t) x + v (0,t)) - inner ℝ q (s • q - u) -
        (a - ‖q‖ ^ 2 / 2) * s) = 2 * inner ℝ (P (t+s) - q) u := by
    simp only [inner_add_right, inner_sub_right, inner_sub_left]
    ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith

lemma slice_slopes_bounded (C0 : ℝ) (v : E × ℝ → ℝ)
    (P : ℝ → E) (he : ∀ x t, v (x,t) = inner ℝ (P t) x + v (0,t))
    (hf : Fits C0 v) (s t : ℝ) : ‖P s - P t‖ ≤ 2*C0 := by
  let R := 1 + |s-t|
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨q,a,hq⟩ := hf 0 t R hR
  have h1 := slice_slope_bound_at_fit C0 v P he hR hq
  have h2 := slice_slope_bound_at_offset C0 v P he hR hq (s-t)
    (by dsimp [R]; linarith)
  rw [add_sub_cancel] at h2
  calc
    ‖P s-P t‖ ≤ ‖P s-q‖ + ‖q-P t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖P s-q‖ + ‖P t-q‖ := by rw [norm_sub_rev q (P t)]
    _ ≤ 2*C0 := by linarith

end Submission.Obl.iharm_jensen_extremizing_sequence
