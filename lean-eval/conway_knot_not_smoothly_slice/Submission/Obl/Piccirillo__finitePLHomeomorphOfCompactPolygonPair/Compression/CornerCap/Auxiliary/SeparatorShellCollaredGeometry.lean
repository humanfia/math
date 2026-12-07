-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/SeparatorShellCollaredGeometry.lean.
import Mathlib

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SeparatorShellCollaredGeometry
section

open Set

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_separator_shell_collared_geometry.eq_of_same_frontier, obligation o284, Submission/Obl/hs_separator_shell_collared_geometry/DomainUniqueness.lean:9-44, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o240/x0452 `DomainUniqueness.lean`, commit dde239f2d13e.
--   where it stands there: namespace Submission.Obl.hs_separator_shell_collared_geometry | open Set
/-- A relatively compact open set with the same frontier as a connected bounded
domain with connected exterior is that domain. -/
theorem eq_of_same_frontier {X : Type*} [TopologicalSpace X] [NoncompactSpace X]
    {D B : Set X} (hDo : IsOpen D) (hD : IsPreconnected D)
    (hDc : IsCompact (closure D)) (hExt : IsPreconnected (closure D)ᶜ)
    (hBo : IsOpen B) (hBc : IsCompact (closure B)) (hBne : B.Nonempty)
    (hfront : frontier B = frontier D) : B = D := by
  have hBD : B ⊆ D := by
    intro x hxB
    by_contra hxD
    have hxExt : x ∈ (closure D)ᶜ := by
      intro hxcl
      have hxF : x ∈ frontier B := by
        rw [hfront, hDo.frontier_eq]
        exact ⟨hxcl, hxD⟩
      exact hxF.2 ((hBo.interior_eq.symm ▸ hxB))
    have hExtB : (closure D)ᶜ ⊆ B :=
      hExt.subset_of_closure_inter_subset hBo ⟨x, hxExt, hxB⟩ (by
        intro y hy
        rcases closure_eq_self_union_frontier B ▸ hy.1 with hyB | hyF
        · exact hyB
        · exact (hy.2 (frontier_subset_closure (hfront ▸ hyF))).elim)
    apply (hDc.union hBc).ne_univ
    apply eq_univ_of_forall
    intro y
    by_cases hyD : y ∈ closure D
    · exact Or.inl hyD
    · exact Or.inr (subset_closure (hExtB hyD))
  apply Subset.antisymm hBD
  apply hD.subset_of_closure_inter_subset hBo
  · exact hBne.mono (fun _ hx => ⟨hBD hx, hx⟩)
  · intro x hx
    rcases closure_eq_self_union_frontier B ▸ hx.1 with hxB | hxF
    · exact hxB
    · have hxFD : x ∈ frontier D := hfront ▸ hxF
      exact (hxFD.2 ((hDo.interior_eq.symm ▸ hx.2))).elim

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SeparatorShellCollaredGeometry
