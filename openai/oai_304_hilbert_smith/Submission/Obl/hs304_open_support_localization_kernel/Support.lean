import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_open_core_image_duality.SupportSubcategory

set_option autoImplicit false

namespace Submission.Obl.hs304_open_support_localization_kernel

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_open_core_image_duality

/-- A compact support in the open source is equivalent to a compact ambient
support contained in the image. -/
theorem openSupport_eq_coreSupportIn (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsEmbedding i) :
    openSupport X U i = coreSupportIn X.top (Set.range i) := by
  funext A
  apply propext
  change openSupport X U i A ↔ compactSupportIn X.top (Set.range i) A.obj
  rw [compactSupportIn_iff_cohomology]
  constructor
  · rintro ⟨K, hK, hA⟩
    exact ⟨i '' K, hK.image i.continuous, Set.image_subset_range i K, hA⟩
  · rintro ⟨S, hS, hSi, hA⟩
    refine ⟨i ⁻¹' S, hi.isInducing.isCompact_preimage' hS hSi, ?_⟩
    simpa only [Set.image_preimage_eq_of_subset hSi] using hA

/-- The literal compact open-support condition is triangulated. -/
theorem openSupport_triangulated (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i)
    [(testObjects X.top).IsTriangulated] : (openSupport X U i).IsTriangulated := by
  rw [openSupport_eq_coreSupportIn X U i hi.isEmbedding]
  exact coreSupportIn_triangulated X.top (Set.range i)

/-- The literal compact open-support condition is closed under retracts. -/
theorem openSupport_retracts (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSupport X U i).IsStableUnderRetracts := by
  rw [openSupport_eq_coreSupportIn X U i hi.isEmbedding]
  exact coreSupportIn_retracts X.top (Set.range i)

end Submission.Obl.hs304_open_support_localization_kernel
