-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/OpenContractibleBasis.lean.
-- Original provenance comments are retained below.
import Submission.Lib.HS304TestTopology.ContractibleBasis

/-! The contractible neighbourhood basis restricts to every actual open subspace. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open TopologicalSpace
open Submission.Lib.HS304TestTopology

theorem hasContractibleOpenBasis_open {X : Type*} [TopologicalSpace X]
    (hX : HasContractibleOpenBasis X) (U : Opens X) : HasContractibleOpenBasis U := by
  intro x V hV hxV
  have hVo : IsOpen (Subtype.val '' V : Set X) :=
    U.isOpen.isOpenMap_subtype_val _ hV
  obtain ⟨W, hW, hxW, hWV, hWc⟩ := hX x.val (Subtype.val '' V) hVo ⟨x, hxV, rfl⟩
  have hWr : W ⊆ Set.range (Subtype.val : U → X) := by
    intro y hy
    obtain ⟨v, _, rfl⟩ := hWV hy
    exact ⟨v, rfl⟩
  refine ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtype_val, hxW, ?_, ?_⟩
  · intro y hy
    obtain ⟨v, hv, he⟩ := hWV hy
    have he' : v = y := Subtype.ext he
    exact he' ▸ hv
  · exact (Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange hWr).contractibleSpace_iff.mpr hWc

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
