import Mathlib

namespace Submission.Obl.k4_quadratic_sheet_continuation

theorem differentiableOn_iteratedDeriv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set ℂ} (hU : IsOpen U) {g : ℂ → F}
    (hg : DifferentiableOn ℂ g U) (k : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv k g) U := by
  induction k with
  | zero => simpa using hg
  | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv hU

/-- Integrating a bound for the top complex derivative along the real unit
segment costs only the initial lower jets. -/
theorem norm_le_initial_jets_add_top_deriv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set ℂ} (hU : IsOpen U)
    (hseg : segment ℝ (0 : ℂ) 1 ⊆ U) {g : ℂ → F}
    (hg : DifferentiableOn ℂ g U) (k : ℕ) {V M : ℝ}
    (hV : 0 ≤ V) (hM : 0 ≤ M)
    (hjet : ∀ j < k, ‖iteratedDeriv j g 0‖ ≤ V)
    (htop : ∀ t ∈ segment ℝ (0 : ℂ) 1, ‖iteratedDeriv k g t‖ ≤ M) :
    ∀ t ∈ segment ℝ (0 : ℂ) 1, ‖g t‖ ≤ (k : ℝ) * V + M := by
  induction k generalizing g with
  | zero => simpa using htop
  | succ k ih =>
    have hzero : ‖g 0‖ ≤ V := by simpa using hjet 0 (Nat.zero_lt_succ k)
    have hd : ∀ t ∈ segment ℝ (0 : ℂ) 1,
        ‖deriv g t‖ ≤ (k : ℝ) * V + M := by
      apply ih (hg.deriv hU)
      · intro j hj
        simpa only [← iteratedDeriv_succ'] using hjet (j + 1) (by omega)
      · simpa only [← iteratedDeriv_succ'] using htop
    intro t ht
    have htnorm : ‖t‖ ≤ 1 := by
      have hmem : t ∈ Metric.closedBall (0 : ℂ) 1 :=
        (convex_closedBall (0 : ℂ) 1).segment_subset (by simp) (by simp) ht
      simpa using hmem
    have hdiff : ‖g t - g 0‖ ≤ ((k : ℝ) * V + M) * ‖t‖ := by
      simpa using Convex.norm_image_sub_le_of_norm_deriv_le
        (fun x hx => hg.differentiableAt (hU.mem_nhds (hseg hx))) hd
        (convex_segment (𝕜 := ℝ) (0 : ℂ) 1)
        (left_mem_segment ℝ (0 : ℂ) 1) ht
    calc
      ‖g t‖ ≤ ‖g 0‖ + ‖g t - g 0‖ := by
        simpa only [add_sub_cancel, add_comm] using norm_add_le (g t - g 0) (g 0)
      _ ≤ V + ((k : ℝ) * V + M) * ‖t‖ := add_le_add hzero hdiff
      _ ≤ V + ((k : ℝ) * V + M) * 1 :=
        add_le_add_right (mul_le_mul_of_nonneg_left htnorm (by positivity)) V
      _ = ((k + 1 : ℕ) : ℝ) * V + M := by push_cast; ring

end Submission.Obl.k4_quadratic_sheet_continuation
