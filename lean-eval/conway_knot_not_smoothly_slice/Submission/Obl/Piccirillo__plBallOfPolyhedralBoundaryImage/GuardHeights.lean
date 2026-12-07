-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/GuardHeights.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.VertexBands

/-! Isolate each attained vertex in an arbitrarily narrow slab. -/

open Set LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

noncomputable def guardHeights (q : Frame) (V : Set R3) (r : R3 → ℝ) : Set ℝ :=
  height q '' V ∪ (fun v => height q v - r v) '' V ∪ (fun v => height q v + r v) '' V

theorem guards_finite {V : Set R3} (hV : V.Finite) (q : Frame) (r : R3 → ℝ) :
    (guardHeights q V r).Finite := ((hV.image _).union (hV.image _)).union (hV.image _)

theorem heights_subset_guards (q : Frame) (V : Set R3) (r : R3 → ℝ) :
    height q '' V ⊆ guardHeights q V r := fun _ h => Or.inl (Or.inl h)

/-- If the guarded set contains only one attained event, the complete connected
surface lies inside both guards of each vertex whose height it attains. -/
theorem narrow_at_vertex {q : Frame} {V S : Set R3} {r : R3 → ℝ}
    (hc : IsPreconnected S) (hr : ∀ v ∈ V, 0 < r v)
    (h : (guardHeights q V r ∩ height q '' S).Subsingleton) :
    ∀ v ∈ V, height q v ∈ height q '' S → ∀ x ∈ S, |height q x - height q v| < r v := by
  have hc' := (hc.image _ (height q).continuous_of_finiteDimensional.continuousOn).ordConnected
  intro v hv ha x hx
  have hx' := mem_image_of_mem (height q) hx
  have hv' : height q v ∈ guardHeights q V r := heights_subset_guards q V r (mem_image_of_mem _ hv)
  have hp := hr v hv
  apply abs_lt.mpr
  constructor
  · by_contra! hn
    have hlow : height q v - r v ∈ height q '' S := hc'.out hx' ha ⟨by linarith,by linarith⟩
    have hlow' : height q v - r v ∈ guardHeights q V r := Or.inl (Or.inr ⟨v,hv,rfl⟩)
    have he := h ⟨hlow',hlow⟩ ⟨hv',ha⟩
    linarith
  · by_contra! hn
    have hhi : height q v + r v ∈ height q '' S := hc'.out ha hx' ⟨by linarith,by linarith⟩
    have hhi' : height q v + r v ∈ guardHeights q V r := Or.inr ⟨v,hv,rfl⟩
    have he := h ⟨hhi',hhi⟩ ⟨hv',ha⟩
    linarith

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
