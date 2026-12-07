import Mathlib

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_crossing_empty_bigon
open Set

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_crossing_empty_bigon.nonzero_sign_of_preconnected, obligation o154, Submission/Obl/hs_surface_crossing_empty_bigon/NonzeroSign.lean:8-25, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o107/x0268, commit 24ab385,
--     Submission/Obl/hs_surface_circle_intersection_reduction/ContactGeometry.lean.
/-- A nonvanishing continuous real function on a preconnected set has a
constant strict sign. -/
theorem nonzero_sign_of_preconnected {A : Type*} [TopologicalSpace A]
    {s : Set A} (hs : IsPreconnected s) {f : A → ℝ}
    (hf : ContinuousOn f s) (hne : ∀ x ∈ s, f x ≠ 0) :
    (∀ x ∈ s, 0 < f x) ∨ (∀ x ∈ s, f x < 0) := by
  by_cases hp : ∃ x ∈ s, 0 < f x
  · obtain ⟨x, hx, hxp⟩ := hp
    left
    intro y hy
    by_contra hyp
    obtain ⟨z, hz, hfz⟩ := hs.intermediate_value hy hx hf
      ⟨le_of_not_gt hyp, hxp.le⟩
    exact hne z hz hfz
  · right
    intro x hx
    have hnp : ¬ 0 < f x := fun h => hp ⟨x, hx, h⟩
    exact lt_of_le_of_ne (le_of_not_gt hnp) (hne x hx)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_crossing_empty_bigon
end

end
