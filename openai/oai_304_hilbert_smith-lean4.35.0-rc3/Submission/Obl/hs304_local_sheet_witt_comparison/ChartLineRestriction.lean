import Submission.Obl.hs304_local_sheet_witt_comparison.RestrictionLines
import Submission.Obl.hs304_local_sheet_witt_comparison.CoverGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_sheet_witt_comparison

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance chartLinesDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance chartLinesAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance chartLinesTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance chartLinesTestLinear (X : TopCat.{0}) : Linear ℝ (TestCategory X) := testLinear X
local instance chartLinesLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The specified inclusion into the local category is linear, since its
underlying functor is the actual full-subcategory inclusion. -/
theorem inclusionDuality_linear {j : ℕ} (T : Geometry j) (X : TestSpace)
    (A B : TestCategory X.top) (r : ℝ) (f : A ⟶ B) :
    (T.inclusionDuality X).functor.map (r • f) = r • (T.inclusionDuality X).functor.map f := by
  have : (coreToLocal (T.localData X)).Linear ℝ := ⟨fun _ _ => rfl⟩
  have : (T.inclusionDuality X).functor.Linear ℝ :=
    Functor.linear_of_iso ℝ (T.inclusionUnderlying X).symm
  exact Functor.map_smul _ r f

/-- The actual chart restriction preserves all coefficient scalars. -/
theorem chartRestriction_linear {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (A B : TestCategory X.top) (r : ℝ) (f : A ⟶ B) :
    (chartRestriction T X U i hi).functor.map (r • f) =
      r • (chartRestriction T X U i hi).functor.map f := by
  change (T.localTheory.restrict X U i hi).functor.map
    ((T.inclusionDuality X).functor.map (r • f)) = _
  rw [inclusionDuality_linear, T.localTheory.restrictionLinear]
  rfl

/-- Isometry between constant-line forms on a connected test space can be
checked on one connected nonempty open chart. -/
def chartRestriction_reflects_line_isometry {j : ℕ} (T : Geometry j)
    (X U : TestSpace) [ConnectedSpace X.top] [ConnectedSpace U.top]
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (A B : (T.duality X).Form)
    (hA : A.obj.obj ≅ realConstantComplex X.top)
    (hB : B.obj.obj ≅ realConstantComplex X.top)
    (e : ((chartRestriction T X U i hi).mapForm A).Isometry
      ((chartRestriction T X U i hi).mapForm B)) : A.Isometry B := by
  let a := (testInclusion X.top).preimageIso (hA ≪≫ hB.symm)
  have hsource : ∀ f : A.obj ⟶ A.obj, ∃ r : ℝ, f = r • 𝟙 A.obj := by
    intro f
    obtain ⟨r, hr⟩ :=
      Submission.Obl.hs304_local_orientation_underlying_normalization.localConstant_end_scalar
        (T.localData X) ((coreToLocal (T.localData X)).obj A.obj) hA
        ((coreToLocal (T.localData X)).map f)
    refine ⟨r, ?_⟩
    apply ObjectProperty.hom_ext
    exact congrArg (fun k => k.hom) hr
  let hFA := chartRestrictionConstantIso T X U i hi A.obj hA
  exact reflect_line_isometry (chartRestriction T X U i hi)
    (chartRestriction_linear T X U i hi) A B a hsource
    (Submission.Obl.hs304_local_orientation_underlying_normalization.localConstant_end_scalar
      (T.localData U) ((chartRestriction T X U i hi).functor.obj A.obj) hFA)
    (Submission.Obl.hs304_local_orientation_underlying_normalization.localConstant_id_ne_zero
      (T.localData U) ((chartRestriction T X U i hi).functor.obj A.obj) hFA) e

end

end Submission.Obl.hs304_local_sheet_witt_comparison
