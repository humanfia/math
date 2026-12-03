import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304TestTopology.ContractibleBasis

set_option autoImplicit false

namespace Submission.Obl.hs304_product_open_direct_image_cohomology

open Submission.Lib.HS304TestTopology

/-- The contractible open neighbourhood basis restricts along an open embedding. -/
theorem contractibleOpenBasis_of_openEmbedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : HasContractibleOpenBasis X)
    (e : Y → X) (he : Topology.IsOpenEmbedding e) : HasContractibleOpenBasis Y := by
  intro y U hU hy
  obtain ⟨S, hSo, hyS, hSU, hSc⟩ := hX (e y) (e '' U)
    (he.isOpenMap U hU) ⟨y, hy, rfl⟩
  refine ⟨e ⁻¹' S, hSo.preimage he.continuous, hyS, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw, hew⟩ := hSU hz
    exact he.injective hew ▸ hw
  · have hSR : S ⊆ Set.range e := hSU.trans (Set.image_subset_range _ _)
    exact (he.toIsEmbedding.homeomorphOfSubsetRange hSR).contractibleSpace_iff.mpr hSc

/-- Every open region of the standard sphere has the required base neighbourhoods. -/
theorem sphereOpenContractibleBasis (d : ℕ)
    (W : TopologicalSpace.Opens (Submission.Lib.HS304SheafWitt.TestSpace.sphere d).top) :
    HasContractibleOpenBasis W :=
  contractibleOpenBasis_of_openEmbedding sphere_hasContractibleOpenBasis
    Subtype.val W.isOpenEmbedding

end Submission.Obl.hs304_product_open_direct_image_cohomology
