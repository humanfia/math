import Mathlib
import ChallengeDeps

open Filter
open scoped Topology

namespace Submission.Obl.iharm_final_fitted_limit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The image of the terminal point in a frame based at `(x,R)`. -/
lemma terminal_image (b x p : E) {R : ℝ} (hR : 0 < R) :
    (x + R • (R⁻¹ • (b - x + R • p)) + (R * ((0 : ℝ) - 1)) • p,
      R * (0 : ℝ)) = (b, 0) := by
  simp only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, zero_sub, mul_neg,
    mul_one, neg_smul, mul_zero, Prod.mk.injEq, and_true]
  abel

lemma terminal_bound (b x p : E) {R K : ℝ} (hR : 0 < R)
    (h : ‖b - x + R • p‖ ≤ K * R) :
    ‖R⁻¹ • (b - x + R • p)‖ ≤ K := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_eq_div]
  exact (div_le_iff₀ hR).2 h

omit [InnerProductSpace ℝ E] in
/-- Passing to a subsequence preserves local uniform convergence. -/
lemma locally_uniform_subseq {u : ℕ → E × ℝ → ℝ} {f : E × ℝ → ℝ}
    (hu : TendstoLocallyUniformly u f atTop) {s : ℕ → ℕ} (hs : StrictMono s) :
    TendstoLocallyUniformly (fun n => u (s n)) f atTop := by
  intro V hV z
  obtain ⟨t, ht, h⟩ := hu V hV z
  exact ⟨t, ht, hs.tendsto_atTop.eventually h⟩

end Submission.Obl.iharm_final_fitted_limit
