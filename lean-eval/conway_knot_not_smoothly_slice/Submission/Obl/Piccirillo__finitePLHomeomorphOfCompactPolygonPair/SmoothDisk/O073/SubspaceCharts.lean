import Mathlib

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_filling_graph_extension

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.isOpenEmbedding_subspace_inclusion, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/SubspaceCharts.lean:8-23, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o054 branch x0132, SubspaceCharts.lean.
/-- An open subset of an ambient space embeds openly in any subspace
containing it. -/
theorem isOpenEmbedding_subspace_inclusion
    {X : Type*} [TopologicalSpace X] (S U : Set X) (hU : IsOpen U) (hUS : U ⊆ S) :
    Topology.IsOpenEmbedding (fun z : U => (⟨z.val, hUS z.property⟩ : S)) := by
  refine ⟨Topology.IsEmbedding.subtypeVal.codRestrict S _, ?_⟩
  have heq : Set.range (fun z : U => (⟨z.val, hUS z.property⟩ : S)) =
      (Subtype.val : S → X) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact z.property
    · intro hx
      exact ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩
  rw [heq]
  exact hU.preimage continuous_subtype_val

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_filling_graph_extension
end

end
