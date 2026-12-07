import Mathlib

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

/-- Shrink the inverse-function chart so its inverse is smooth throughout its target. -/
theorem exists_smooth_local_inverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} (hf : ContDiff ℝ ∞ f) {p : E}
    (hd : HasFDerivAt f (ContinuousLinearMap.id ℝ E) p) :
    ∃ e : OpenPartialHomeomorph E E, (e : E → E) = f ∧ p ∈ e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  let S := (fderiv ℝ f) ⁻¹' range (fun e : E ≃L[ℝ] E => (e : E →L[ℝ] E))
  have hS : IsOpen S := ContinuousLinearEquiv.isOpen.preimage (hf.continuous_fderiv (by simp))
  have hp : p ∈ S := ⟨ContinuousLinearEquiv.refl ℝ E, hd.fderiv.symm⟩
  let e₀ := hf.contDiffAt.toOpenPartialHomeomorph f
    (show HasFDerivAt f (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) p from hd) (by simp)
  let e := e₀.restr S
  have he : (e : E → E) = f := rfl
  have hsource : e.source = e₀.source ∩ S := by simp [e, hS.interior_eq]
  refine ⟨e, he, ?_, ?_⟩
  · rw [hsource]
    exact ⟨hf.contDiffAt.mem_toOpenPartialHomeomorph_source
      (f' := ContinuousLinearEquiv.refl ℝ E) hd (by simp), hp⟩
  · intro y hy
    have hz : e.symm y ∈ S := by
      have hm := e.map_target hy
      rw [hsource] at hm
      exact hm.2
    obtain ⟨L, hL⟩ := hz
    change (L : E →L[ℝ] E) = fderiv ℝ f (e.symm y) at hL
    apply ContDiffAt.contDiffWithinAt
    apply e.contDiffAt_symm (f₀' := L) hy
    · rw [he, hL]
      exact ((hf.differentiable (by simp)) (e.symm y)).hasFDerivAt
    · rw [he]
      exact hf.contDiffAt

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
