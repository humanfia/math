-- Adapted from this LOT tree, o242 (hs304_translated_pole_localization_data), branch x1196
-- at e6f20f1f, file TrackedTranslatedCylinder.lean; only the namespace and module paths are changed.
-- Credits of that file, if any, follow.
import Submission.Obl.hs304_translated_region_contraction.Degree.TranslatedCylinder
import Submission.Obl.hs304_translated_region_contraction.Degree.MappedCylinderLagrangian

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_translated_region_contraction

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_cylinder_neutral

noncomputable section

local instance trackedDegreeCylinderDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance trackedDegreeCylinderTest (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance trackedDegreeCylinderLinear (X : TopCat.{0}) :
    Linear ℝ (TestCategory X) := testLinear X

variable {j : ℕ} (T : Geometry j)

/-- Endpoint normalization leaves the actual constant-cylinder functor
in the geometric cylinder data unchanged. -/
theorem geometryNormalizedDegreeCylinderData_P (X Z : TestSpace)
    (e : unitInterval × X.top ≃ₜ Z.top) (r : ℤ) :
    (geometryNormalizedDegreeCylinderData T X Z e r).P =
      coreCylinder X Z e (cylinderCore_preserves X Z e) := rfl

/-- Its retained ambient carrier is the actual cylinder inverse image. -/
def geometryNormalizedDegreeCylinderUnderlyingIso (X Z : TestSpace)
    (e : unitInterval × X.top ≃ₜ Z.top) (r : ℤ) :
    (geometryNormalizedDegreeCylinderData T X Z e r).P ⋙ testInclusion Z.top ≅
      testInclusion X.top ⋙ ambientCylinder X Z e :=
  coreCylinderUnderlyingIso X Z e (cylinderCore_preserves X Z e)

def geometryNormalizedDegreeCylinderForm (X Z : TestSpace)
    (e : unitInterval × X.top ≃ₜ Z.top) (r : ℤ)
    (A : ((geometryDegreeData T X).degree r).duality.Form) :
    ((geometryDegreeData T Z).degree r).duality.Form :=
  AbstractCylinder.cylinderForm
    (geometryDegreeCylinderSection T X Z e r 0).sectionFunctor.toDualityFunctor
    (geometryDegreeCylinderSection T X Z e r 1).sectionFunctor.toDualityFunctor A

/-- The all-degree neutral cylinder has an actual lagrangian on the
specified inverse-image object. Its identity is retained for restriction
to the semialgebraic category and to the required support. -/
theorem geometryNormalizedDegreeCylinder_lagrangian (X Z : TestSpace)
    (e : unitInterval × X.top ≃ₜ Z.top) (r : ℤ)
    (A : ((geometryDegreeData T X).degree r).duality.Form) :
    ∃ L : (geometryNormalizedDegreeCylinderForm T X Z e r A).Lagrangian,
      L.obj = (coreCylinder X Z e (cylinderCore_preserves X Z e)).obj A.obj :=
  CylinderTrack.cylinderForm_lagrangian ((geometryDegreeData T Z).degree r).exact
    (geometryDegreeCylinderSection T X Z e r 0).sectionFunctor
    (geometryDegreeCylinderSection T X Z e r 1).sectionFunctor
    (geometryDegreePush T Z X (cylinderProjection e) r)
    (geometryNormalizedDegreeCylinderData T X Z e r)
    (geometryDegreeCylinderSection T X Z e r 0).identity
    (geometryDegreeCylinderSection T X Z e r 1).identity A

/-- The actual proper push keeps this specified lagrangian in every
integer degree. Object membership can therefore be checked on the
geometric pushed inverse image itself. -/
theorem geometryNormalizedDegreeCylinder_mapped_lagrangian (X Z Y : TestSpace)
    (e : unitInterval × X.top ≃ₜ Z.top) (f : C(Z.top, Y.top)) (r : ℤ)
    (A : ((geometryDegreeData T X).degree r).duality.Form) :
    ∃ L : ((geometryDegreePush T Z Y f r).toDualityFunctor.mapForm
        (geometryNormalizedDegreeCylinderForm T X Z e r A)).Lagrangian,
      L.obj = (geometryDegreePush T Z Y f r).functor.obj
        ((coreCylinder X Z e (cylinderCore_preserves X Z e)).obj A.obj) :=
  CylinderTrack.mapped_cylinder_lagrangian ((geometryDegreeData T Z).degree r).exact
    (geometryDegreeCylinderSection T X Z e r 0).sectionFunctor
    (geometryDegreeCylinderSection T X Z e r 1).sectionFunctor
    (geometryDegreePush T Z X (cylinderProjection e) r)
    (geometryNormalizedDegreeCylinderData T X Z e r)
    (geometryDegreeCylinderSection T X Z e r 0).identity
    (geometryDegreeCylinderSection T X Z e r 1).identity
    (geometryDegreePush T Z Y f r) A

end
end Submission.Obl.hs304_translated_region_contraction
