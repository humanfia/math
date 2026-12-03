import Submission.Obl.iharm_liouville.Interfaces
import Submission.Obl.iharm_liouville.DirectedRigidity

namespace Submission.Obl.iharm_liouville

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translate the algebraic rigidity theorem to an arbitrary spatial base point. -/
theorem affine_of_directed_comparison_at (v : E × ℝ → ℝ) (b : E) (B : ℝ)
    (hc : ∀ (x y : E) (t r : ℝ), 0 < r →
      v (y, t + r) - v (x, t) ≤ B * r + ‖y - x‖ ^ 2 / (2 * r))
    (hp : ∀ r : ℝ, 0 < r → ∃ y : E,
      v (y, r) = v (b, 0) + B * r + ‖y - b‖ ^ 2 / (2 * r))
    (hm : ∀ r : ℝ, 0 < r → ∃ y : E,
      v (y, -r) = v (b, 0) - B * r - ‖y - b‖ ^ 2 / (2 * r)) :
    IsAffine v := by
  let V : E × ℝ → ℝ := fun z => v (z.1 + b, z.2)
  have hcV : DirectedComparison V B := by
    intro x y t r hr
    simpa [V] using hc (x + b) (y + b) t r hr
  have hpV : ∀ r : ℝ, 0 < r → ∃ y : E,
      V (y, r) = V (0, 0) + B * r + ‖y‖ ^ 2 / (2 * r) := by
    intro r hr
    obtain ⟨y, hy⟩ := hp r hr
    refine ⟨y - b, ?_⟩
    simpa [V] using hy
  have hmV : ∀ r : ℝ, 0 < r → ∃ y : E,
      V (y, -r) = V (0, 0) - B * r - ‖y‖ ^ 2 / (2 * r) := by
    intro r hr
    obtain ⟨y, hy⟩ := hm r hr
    refine ⟨y - b, ?_⟩
    simpa [V] using hy
  obtain ⟨p, hp⟩ := affine_of_directed_comparison hcV hpV hmV
  refine ⟨p, B - ‖p‖ ^ 2 / 2, v (b, 0) - inner ℝ p b, ?_⟩
  intro x t
  have h := hp (x - b) t
  simp only [V, sub_add_cancel, zero_add, inner_sub_right] at h
  linarith

end Submission.Obl.iharm_liouville
