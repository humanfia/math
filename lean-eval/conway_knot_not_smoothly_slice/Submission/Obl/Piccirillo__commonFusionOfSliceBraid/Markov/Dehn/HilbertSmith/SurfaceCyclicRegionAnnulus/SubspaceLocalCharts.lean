import Mathlib

noncomputable section

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_surface_cyclic_region_annulus
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_cyclic_region_annulus.exists_subspace_chart_of_partialHomeomorph, obligation o162, Submission/Obl/hs_surface_cyclic_region_annulus/SubspaceLocalCharts.lean:8-46, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same-tree o108 branch x0279, commit 3606401, SubspaceLocalCharts.lean.
--   where it stands there: namespace Submission.Obl.hs_surface_cyclic_region_annulus | open Set Topology
/-- Matching two subsets in a partial chart gives a partial chart between
their subspaces. Neither subset has to be open in the ambient space. -/
theorem exists_subspace_chart_of_partialHomeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (S : Set X) (T : Set Y)
    (hmem : ∀ y ∈ e.source, y ∈ S ↔ e y ∈ T)
    (x : S) (hx : x.val ∈ e.source) :
    ∃ f : OpenPartialHomeomorph S T, x ∈ f.source := by
  classical
  let V : Set S := (Subtype.val : S → X) ⁻¹' e.source
  have hV : IsOpen V := e.open_source.preimage continuous_subtype_val
  let : Nonempty V := ⟨⟨x, hx⟩⟩
  let g : V → T := fun z => ⟨e z.val.val, (hmem z.val.val z.property).mp z.val.property⟩
  let i : V → e.source := fun z => ⟨z.val.val, z.property⟩
  have hi : IsEmbedding i :=
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict e.source _
  have hgi : IsEmbedding g := (e.isEmbedding_restrict.comp hi).codRestrict T _
  have hrange : range g = (Subtype.val : T → Y) ⁻¹' e.target := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact e.map_source z.property
    · intro hy
      have hzS : e.symm y.val ∈ S := (hmem _ (e.map_target hy)).mpr (by
        rw [e.right_inv hy]
        exact y.property)
      exact ⟨⟨⟨e.symm y.val, hzS⟩, e.map_target hy⟩, Subtype.ext (e.right_inv hy)⟩
  have hgo : IsOpenEmbedding g :=
    ⟨hgi, hrange ▸ e.open_target.preimage continuous_subtype_val⟩
  let l := hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : V → S)
  let k := hgo.toOpenPartialHomeomorph g
  refine ⟨l.symm.trans k, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  constructor
  · change x ∈ l.target
    simp only [l, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨⟨x, hx⟩, rfl⟩
  · change l.symm x ∈ k.source
    exact mem_univ _

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_surface_cyclic_region_annulus
end

end
