import Mathlib

/-! # A uniform finite-mode approximation on a compact family of fields -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.FiniteModes

open Filter Set Metric
open scoped Topology RealInnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (b : HilbertBasis ι ℝ V)

def projection (s : Finset ι) : V →L[ℝ] V :=
  ∑ i ∈ s, (innerSL ℝ (b i)).smulRight (b i)

theorem projection_apply (s : Finset ι) (x : V) :
    projection b s x = ∑ i ∈ s, (b.repr x i) • b i := by
  simp [projection, b.repr_apply_apply]

theorem norm_projection (s : Finset ι) (x : V) : ‖projection b s x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg x)
  rw [projection_apply, ← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
  have h := b.orthonormal.sum_inner_products_le (s := s) x
  simp only [Real.norm_eq_abs, sq_abs] at h
  simpa only [b.repr_apply_apply, conj_trivial, pow_two] using h

/-- The cutoff can be chosen after the entire compact family has been fixed. -/
theorem exists_projection {K : Set V} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, ∀ x ∈ K, ‖x - projection b s x‖ ≤ ε := by
  classical
  obtain ⟨T,_,hT,hcover⟩ := hK.finite_cover_balls (show 0 < ε/4 by positivity)
  have eventual (y : V) : ∀ᶠ s : Finset ι in atTop, ‖y - projection b s y‖ < ε/4 := by
    have h : Tendsto (fun s => projection b s y) atTop (𝓝 y) := by
      simp_rw [projection_apply]
      exact b.hasSum_repr y
    simpa only [dist_eq_norm, norm_sub_rev (projection b _ y) y] using
      (Metric.tendsto_nhds.mp h (ε/4) (by positivity))
  obtain ⟨s,hs⟩ := ((hT.eventually_all).mpr fun y _ => eventual y).exists
  refine ⟨s,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hcover hx)
  obtain ⟨hyT,hxy⟩ := mem_iUnion.mp hy
  have near := mem_ball_iff_norm.mp hxy
  have hp := norm_projection b s (y-x)
  rw [map_sub,norm_sub_rev y x] at hp
  have eq : x - projection b s x = (x-y) + (y - projection b s y) +
      (projection b s y - projection b s x) := by abel
  rw [eq]
  calc _ ≤ ‖(x-y) + (y - projection b s y)‖ + ‖projection b s y - projection b s x‖ := norm_add_le ..
       _ ≤ (‖x-y‖ + ‖y-projection b s y‖) + ‖projection b s y - projection b s x‖ :=
         add_le_add (norm_add_le ..) le_rfl
       _ ≤ ε := by linarith [hs y hyT]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.FiniteModes
