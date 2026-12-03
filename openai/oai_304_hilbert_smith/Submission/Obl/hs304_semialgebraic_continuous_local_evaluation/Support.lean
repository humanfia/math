import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_open_core_image_duality.SupportSubcategory

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_semialgebraic_continuous_local_evaluation

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_open_core_image_duality
open scoped Submission.Obl.hs304_open_core_image_duality

noncomputable section

local instance supportDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance supportTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- The two literal compact-support predicates agree for an open embedding.
The right side is the supported core category constructed in accepted o177. -/
theorem openSupport_eq_coreSupportIn (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) :
    openSupport X U i = coreSupportIn X.top (Set.range i) := by
  funext A
  apply propext
  change openSupport X U i A ↔ compactSupportIn X.top (Set.range i) A.obj
  rw [compactSupportIn_iff_cohomology]
  constructor
  · rintro ⟨K, hK, hA⟩
    exact ⟨i '' K, hK.image i.continuous, Set.image_subset_range _ _, hA⟩
  · rintro ⟨S, hS, hSi, hA⟩
    have himage : i '' (i ⁻¹' S) = S := Set.image_preimage_eq_of_subset hSi
    refine ⟨i ⁻¹' S, hi.isEmbedding.isCompact_iff.mpr ?_, ?_⟩
    · simpa only [himage] using hS
    · simpa only [himage] using hA

/-- The actual open-support subcategory is triangulated. -/
theorem openSupport_triangulated (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSupport X U i).IsTriangulated := by
  rw [openSupport_eq_coreSupportIn X U i hi]
  infer_instance

/-- The actual open-support subcategory is closed under retracts. -/
theorem openSupport_retracts (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSupport X U i).IsStableUnderRetracts := by
  rw [openSupport_eq_coreSupportIn X U i hi]
  infer_instance

/-- The actual open-support property is closed under isomorphisms. -/
theorem openSupport_closedUnderIsomorphisms (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) :
    (openSupport X U i).IsClosedUnderIsomorphisms := by
  letI := openSupport_retracts X U i hi
  infer_instance

/-- Duality preserves the actual open-support bound. -/
theorem openSupport_dual {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (A : TestCategory X.top) (hA : openSupport X U i A) :
    openSupport X U i ((T.duality X).obj A) := by
  rw [openSupport_eq_coreSupportIn X U i hi] at hA ⊢
  exact coreSupportIn_dual T.localTheory T.duality T.inclusionDuality T.inclusionUnderlying
    X (Set.range i) A hA

/-- An exact duality preserving a triangulated subcategory preserves its cone class. -/
theorem trW_dual {C : Type 1} [Category.{1} C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (D : Duality C) (hD : D.IsExact) (P : ObjectProperty C) [P.IsTriangulated]
    (hP : ∀ A : C, P A → P (D.obj A)) {A B : C} (f : A ⟶ B)
    (hf : P.trW f) : P.trW (D.map f) := by
  obtain ⟨Z, g, h, hS, hZ⟩ := hf
  let S := Triangle.mk f g h
  change P.trW ((D.dualTriangle S).mor₂)
  exact ObjectProperty.trW.mk' P (hD.1 S hS) (hP Z hZ)

/-- The actual chosen duality preserves the open-support denominators. -/
theorem openSupport_trW_dual {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    {A B : TestCategory X.top} (f : A ⟶ B) (hf : (openSupport X U i).trW f) :
    (openSupport X U i).trW ((T.duality X).map f) := by
  letI := openSupport_triangulated X U i hi
  exact trW_dual (T.duality X) (T.exact X) (openSupport X U i)
    (openSupport_dual T X U i hi) f hf

end
end Submission.Obl.hs304_semialgebraic_continuous_local_evaluation
