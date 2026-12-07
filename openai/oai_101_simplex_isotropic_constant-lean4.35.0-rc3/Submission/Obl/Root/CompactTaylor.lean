import Mathlib

/-! Uniform first-order Taylor bounds on compact convex sets. -/

open Set
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.CompactTaylor

variable {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A Lipschitz derivative gives a quadratic Taylor remainder on a convex set. -/
theorem remainder_of_lipschitz_derivative {Φ : H → Y} {S : Set H}
    (hS : Convex ℝ S) (hΦ : ∀ x ∈ S, DifferentiableAt ℝ Φ x)
    {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ Φ y-fderiv ℝ Φ x‖ ≤ K*‖y-x‖)
    {x y : H} (hx : x ∈ S) (hy : y ∈ S) :
    ‖Φ y-Φ x-fderiv ℝ Φ x (y-x)‖ ≤ K*‖y-x‖^2 := by
  have hb : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ Φ z-fderiv ℝ Φ x‖ ≤ K*‖y-x‖ := by
    intro z hz
    exact (hD x hx z (hS.segment_subset hx hy hz)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hK)
  simpa only [pow_two,mul_assoc] using
    (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => hΦ z (hS.segment_subset hx hy hz)) hb
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

/-- C2 regularity at every point of a compact convex set provides one bound
for the derivative and the quadratic Taylor error. No smoothness outside the
set is required. -/
theorem exists_uniform_bound {Φ : H → Y} {S : Set H}
    (hS : IsCompact S) (hSc : Convex ℝ S)
    (hΦ : ∀ x ∈ S, ContDiffAt ℝ 2 Φ x) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ x ∈ S, ‖fderiv ℝ Φ x‖ ≤ K) ∧
      ∀ x ∈ S, ∀ y ∈ S, ‖Φ y-Φ x-fderiv ℝ Φ x (y-x)‖ ≤ K*‖y-x‖^2 := by
  have hD (x : H) (hx : x ∈ S) : ContDiffAt ℝ 1 (fderiv ℝ Φ) x :=
    (hΦ x hx).fderiv_right (by norm_num)
  have hDD : ContinuousOn (fderiv ℝ (fderiv ℝ Φ)) S := fun x hx =>
    ((hD x hx).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn
    (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
  obtain ⟨D,hDb⟩ := hS.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ Φ)) hDD
  let K := max 0 (max C D)
  have hK : 0 ≤ K := le_max_left _ _
  have hCK : C ≤ K := (le_max_left C D).trans (le_max_right _ _)
  have hDK : D ≤ K := (le_max_right C D).trans (le_max_right _ _)
  refine ⟨K,hK,(fun x hx => (hC x hx).trans hCK), ?_⟩
  have hDl : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ Φ y-fderiv ℝ Φ x‖ ≤ K*‖y-x‖ := by
    intro x hx y hy
    exact hSc.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hD x hx).differentiableAt one_ne_zero)
      (fun x hx => (hDb x hx).trans hDK) hx hy
  exact fun x hx y hy => remainder_of_lipschitz_derivative hSc
    (fun x hx => (hΦ x hx).differentiableAt (by norm_num)) hK hDl hx hy

end Submission.Obl.Root.CompactTaylor
