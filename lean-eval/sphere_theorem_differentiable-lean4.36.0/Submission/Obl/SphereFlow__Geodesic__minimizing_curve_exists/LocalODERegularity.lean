import Mathlib

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

/-- Smooth autonomous equations bootstrap a differentiable solution to smoothness on any
set with unique derivatives, including a nondegenerate closed interval. -/
theorem contDiffOn_of_autonomous_ode
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℝ} (hS : UniqueDiffOn ℝ S) {U : Set E} {f : E → E}
    (hf : ContDiffOn ℝ ∞ f U) {α : ℝ → E} (hmap : MapsTo α S U)
    (hα : ∀ t ∈ S, HasDerivWithinAt α (f (α t)) S t) :
    ContDiffOn ℝ ∞ α S := by
  have hd : DifferentiableOn ℝ α S := fun t ht => (hα t ht).differentiableWithinAt
  have heq : EqOn (derivWithin α S) (f ∘ α) S := fun t ht => (hα t ht).derivWithin (hS t ht)
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hd.continuousOn
  | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hS]
      refine ⟨hd, by simp, ?_⟩
      exact ((hf.of_le (by simp)).comp ih hmap).congr (fun t ht => heq ht)

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
