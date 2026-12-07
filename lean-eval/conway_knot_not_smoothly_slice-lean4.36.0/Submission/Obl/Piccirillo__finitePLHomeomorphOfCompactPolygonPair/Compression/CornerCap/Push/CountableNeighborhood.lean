-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/CountableNeighborhood.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.BranchedCoverPathGroupFilling

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_secondCountable_neighborhood, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/CountableNeighborhood.lean:10-37, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology
/-- Only a neighborhood of the compact region needs to be second countable.
This avoids imposing a global countability assumption on the etale level Y. -/
theorem exists_secondCountable_neighborhood
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [SecondCountableTopology Z]
    {q : Y → Z} (hq : IsLocalHomeomorph q) {K : Set Y} (hK : IsCompact K) :
    ∃ W : Set Y, IsOpen W ∧ K ⊆ W ∧ SecondCountableTopology W := by
  classical
  let U : Y → Set Y := fun y => (hq.localInverseAt y).target
  have hU (y : Y) : IsOpen (U y) := (hq.localInverseAt y).open_target
  have hyU (y : Y) : y ∈ U y := hq.self_mem_localInverseAt_target
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover U (fun y _ => (hU y).mem_nhds (hyU y))
  let W : Set Y := ⋃ y ∈ s, U y
  refine ⟨W, isOpen_biUnion (fun y _ => hU y), hs, ?_⟩
  let V : s → Set W := fun i => (Subtype.val : W → Y) ⁻¹' U i
  have hUW (i : s) : U i ⊆ W := by
    intro y hy
    exact mem_iUnion.mpr ⟨i.val, mem_iUnion.mpr ⟨i.property, hy⟩⟩
  letI (i : s) : SecondCountableTopology (U i) :=
    (hq.localInverseAt i).toHomeomorphSourceTarget.symm.secondCountableTopology
  letI (i : s) : SecondCountableTopology (V i) :=
    (Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BranchedCoverPathGroupFilling.subspacePreimageHomeomorph
      (hUW i)).secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U := V)
    (fun i => (hU i).preimage continuous_subtype_val)
  apply eq_univ_of_forall
  intro y
  obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp y.property
  exact mem_iUnion.mpr ⟨⟨i, hi⟩, hy⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
