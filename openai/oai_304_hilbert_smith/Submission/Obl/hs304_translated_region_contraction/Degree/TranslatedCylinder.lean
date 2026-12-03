-- Adapted from this LOT tree, o242 (hs304_translated_pole_localization_data), branch x1196
-- at e6f20f1f, file TranslatedCylinder.lean; only the namespace and module paths are changed.
-- Credits of that file, if any, follow.
import Submission.Obl.hs304_translated_region_contraction.Degree.DegreeCohomology
import Submission.Obl.hs304_compact_cylinder_neutral.NativeCylinderData
import Submission.Obl.hs304_compact_cylinder_neutral.RelativeOrthogonality
import Submission.Obl.hs304_compact_cylinder_neutral.CylinderUnitUnconditional

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_translated_region_contraction

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SemialgebraicWitt

noncomputable section

local instance translatedCylinderTest (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

local instance translatedCylinderLinear (X : TopCat.{0}) : Linear ℝ (TestCategory X) :=
  testLinear X

local instance translatedCylinderDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

open Submission.Obl.hs304_compact_cylinder_neutral

variable {j : ℕ} (T : Geometry j)

/-- The actual interval unit, relative trace and boundary data hold for
the translated geometric dualities in every integer degree. -/
def geometryDegreeCylinderData (X Z : TestSpace) (e : unitInterval × X.top ≃ₜ Z.top) (r : ℤ) :
    AbstractCylinder.CylinderData
      (geometryDegreePush T X Z (cylinderSlice e 0) r).functor
      (geometryDegreePush T X Z (cylinderSlice e 1) r).functor
      (geometryDegreePush T Z X (cylinderProjection e) r).functor := by
  let D := fun X : TestSpace => ((geometryDegreeData T X).degree r).duality
  let F := fun (X Y : TestSpace) (f : C(X.top, Y.top)) => geometryDegreePush T X Y f r
  have αF : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)),
      (F X Y f).functor ⋙ testInclusion Y.top ≅
        testInclusion X.top ⋙ derivedPush (TopCat.ofHom f) := by
    intro X Y f
    simpa only [F, geometryDegreePush_underlying] using T.underlyingPush X Y f
  have hOrthogonal := normalizedRelative_kernelRightOrthogonal D
    (fun X => ((geometryDegreeData T X).degree r).exact) ((2 * j + 3 : ℤ) + r)
    T.ballObject T.ballObjectIso (geometryDegreeBallOtherCohomology T r)
    (geometryDegreeBallInteriorCohomology T r) (geometryDegreeBallBoundaryCohomology T r)
    F αF X Z e
  exact nativeCylinderData X Z e (F X Z (cylinderSlice e 0))
    (F X Z (cylinderSlice e 1)) (F Z X (cylinderProjection e))
    (αF X Z (cylinderSlice e 0)) (αF X Z (cylinderSlice e 1))
    (αF Z X (cylinderProjection e)) (cylinder_unit_isIso X Z e) hOrthogonal

def geometryDegreeCylinderSection (X Z : TestSpace)
    (e : unitInterval × X.top ≃ₜ Z.top) (r : ℤ) (a : unitInterval) :=
  geometryDegreeSection T X Z (cylinderSlice e a) (cylinderProjection e)
    (cylinderSlice_isClosedEmbedding e a).isEmbedding (cylinderProjection_comp_slice e a) r

/-- Transport the actual geometric cylinder to its projection-normalized
endpoint pairings; all three carrier functors remain specified. -/
def geometryNormalizedDegreeCylinderData (X Z : TestSpace)
    (e : unitInterval × X.top ≃ₜ Z.top) (r : ℤ) :
    AbstractCylinder.CylinderData
      (geometryDegreeCylinderSection T X Z e r 0).sectionFunctor.functor
      (geometryDegreeCylinderSection T X Z e r 1).sectionFunctor.functor
      (geometryDegreePush T Z X (cylinderProjection e) r).functor :=
  (geometryDegreeCylinderData T X Z e r).transport
    (geometryDegreeCylinderSection T X Z e r 0).underlying
    (geometryDegreeCylinderSection T X Z e r 1).underlying (Iso.refl _)

/-- The normalized endpoint cylinder is actually neutral in every degree. -/
theorem geometryNormalizedDegreeCylinder_neutral (X Z : TestSpace)
    (e : unitInterval × X.top ≃ₜ Z.top) (r : ℤ)
    (A : ((geometryDegreeData T X).degree r).duality.Form) :
    (AbstractCylinder.cylinderForm
      (geometryDegreeCylinderSection T X Z e r 0).sectionFunctor.toDualityFunctor
      (geometryDegreeCylinderSection T X Z e r 1).sectionFunctor.toDualityFunctor A).IsNeutral :=
  AbstractCylinder.cylinderForm_isNeutral ((geometryDegreeData T Z).degree r).exact
    (geometryDegreeCylinderSection T X Z e r 0).sectionFunctor
    (geometryDegreeCylinderSection T X Z e r 1).sectionFunctor
    (geometryDegreePush T Z X (cylinderProjection e) r)
    (geometryNormalizedDegreeCylinderData T X Z e r)
    (geometryDegreeCylinderSection T X Z e r 0).identity
    (geometryDegreeCylinderSection T X Z e r 1).identity A

/-- The two normalized endpoint pushes agree on the actual integral
native Witt groups in every translated degree. -/
theorem geometryNormalizedDegreeCylinder_wittMap (X Z : TestSpace)
    (e : unitInterval × X.top ≃ₜ Z.top) (r : ℤ) :
    nativeMapWittGroup (geometryDegreeCylinderSection T X Z e r 0).sectionFunctor =
      nativeMapWittGroup (geometryDegreeCylinderSection T X Z e r 1).sectionFunctor := by
  apply nativeWitt_hom_ext
  intro A
  rw [nativeMapWittGroup_class, nativeMapWittGroup_class]
  obtain ⟨B, E, hopp, hsum, hN⟩ := AbstractCylinder.endpoint_neutral_data
    ((geometryDegreeData T Z).degree r).exact
    (geometryDegreeCylinderSection T X Z e r 0).sectionFunctor
    (geometryDegreeCylinderSection T X Z e r 1).sectionFunctor
    (geometryDegreePush T Z X (cylinderProjection e) r)
    (geometryNormalizedDegreeCylinderData T X Z e r)
    (geometryDegreeCylinderSection T X Z e r 0).identity
    (geometryDegreeCylinderSection T X Z e r 1).identity A
  exact add_right_cancel ((nativeWittClass_orthogonal _ hsum).symm.trans
    (nativeWittClass_neutral _ hN) |>.trans (nativeWittClass_opposite _ hopp).symm)

end

end Submission.Obl.hs304_translated_region_contraction
