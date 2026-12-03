import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

noncomputable section

open Set Topology

namespace Submission.Obl.hs304_simply_connected_cw_comparison

universe u v

/-- Maps from a closed subset of a lower-dimensional Euclidean space can be
approximated by maps avoiding the origin. -/
theorem exists_zero_avoiding_approx {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TietzeExtension.{u, v} F]
    (hdim : Module.finrank ℝ E < Module.finrank ℝ F)
    {S : Set E} (hS : IsClosed S) (f : C(S, F)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(S, F), (∀ x, dist (g x) (f x) < ε) ∧ ∀ x, g x ≠ 0 := by
  obtain ⟨fext, hfext⟩ := f.exists_restrict_eq hS
  obtain ⟨h, hdiff, happ, _⟩ := fext.continuous.exists_contDiff_approx 1
    (ε := fun _ ↦ ε / 2) continuous_const (fun _ ↦ half_pos hε)
  have hdense : Dense (range h)ᶜ :=
    (hdiff.differentiable (by norm_num)).dense_compl_range_of_finrank_lt_finrank hdim
  obtain ⟨q, hq, hqdist⟩ := hdense.exists_dist_lt 0 (half_pos hε)
  let g : C(S, F) := ⟨fun x ↦ h x.val - q,
    (hdiff.continuous.comp continuous_subtype_val).sub continuous_const⟩
  refine ⟨g, ?_, ?_⟩
  · intro x
    have hext : fext x.val = f x := ContinuousMap.congr_fun hfext x
    have hclose : dist (h x.val) (f x) < ε / 2 := by
      rw [← hext]
      exact happ x.val
    have hqnorm : ‖q‖ < ε / 2 := by simpa only [dist_zero_left] using hqdist
    have hbound : dist (g x) (f x) ≤ dist (h x.val) (f x) + ‖q‖ := by
      simp only [dist_eq_norm]
      change ‖(h x.val - q) - f x‖ ≤ ‖h x.val - f x‖ + ‖q‖
      rw [show (h x.val - q) - f x = (h x.val - f x) - q by abel]
      exact norm_sub_le _ _
    linarith
  · intro x hx
    exact hq ⟨x.val, sub_eq_zero.mp hx⟩

end Submission.Obl.hs304_simply_connected_cw_comparison
