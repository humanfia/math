import Submission.Obl.hs304_compact_cylinder_neutral.CorePreservation
import Submission.Obl.hs304_compact_cylinder_neutral.CoreRelative

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CompactSourceFunctors
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance canonicalRelativeDerived (Y : TopCat.{0}) : HasDerivedCategory (RealSheaf Y) :=
  derivedChoice Y
local instance canonicalRelativeTriangulated (Y : TopCat.{0}) : (testObjects Y).IsTriangulated :=
  testObjects_triangulated Y

variable (X Z : TestSpace) (e : unitInterval × X.top ≃ₜ Z.top)

/-- Relative interval membership, using the canonical actual endpoint pushes. -/
theorem relativeCylinderCore_preserves :
    testObjects X.top ≤ (testObjects Z.top).inverseImage (ambientRelativeInterval X Z e) :=
  ambientRelativeInterval_preserves_core X Z e (cylinderCore_preserves X Z e)
    (testPush (TopCat.ofHom (cylinderSlice e 0)))
    (testPush (TopCat.ofHom (cylinderSlice e 1))) (Iso.refl _) (Iso.refl _)

/-- Canonical choices in the generic relative-core API. -/
abbrev canonicalCoreRelative : TestCategory X.top ⥤ TestCategory Z.top :=
  coreRelative X Z e (cylinderCore_preserves X Z e)
    (testPush (TopCat.ofHom (cylinderSlice e 0)))
    (testPush (TopCat.ofHom (cylinderSlice e 1))) (Iso.refl _) (Iso.refl _)

abbrev coreRelativeShifted : TestCategory X.top ⥤ TestCategory Z.top :=
  canonicalCoreRelative X Z e ⋙ shiftFunctor (TestCategory Z.top) (1 : ℤ)

def canonicalCoreRelativeUnderlying : canonicalCoreRelative X Z e ⋙ testInclusion Z.top ≅
    testInclusion X.top ⋙ ambientRelativeInterval X Z e := Iso.refl _

def coreRelativeShiftedUnderlying : coreRelativeShifted X Z e ⋙ testInclusion Z.top ≅
    testInclusion X.top ⋙ ambientRelativeInterval X Z e ⋙
      shiftFunctor (Ambient Z.top) (1 : ℤ) :=
  coreRelativeShiftUnderlyingIso X Z e (cylinderCore_preserves X Z e)
    (testPush (TopCat.ofHom (cylinderSlice e 0)))
    (testPush (TopCat.ofHom (cylinderSlice e 1))) (Iso.refl _) (Iso.refl _)

def coreRelativeShiftedIso : coreRelativeShifted X Z e ≅ canonicalCoreRelative X Z e ⋙
    shiftFunctor (TestCategory Z.top) (1 : ℤ) := Iso.refl _

/-- Membership witnesses for the full-subcategory lift do not change the
relative operator. This also covers arbitrary specified endpoint pushes. -/
def coreRelativeShiftCanonicalIso
    (hH : testObjects X.top ≤ (testObjects Z.top).inverseImage (ambientCylinder X Z e))
    (F₀ F₁ : TestCategory X.top ⥤ TestCategory Z.top)
    (α₀ : F₀ ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e 0)
    (α₁ : F₁ ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e 1) :
    coreRelativeShift X Z e hH F₀ F₁ α₀ α₁ ≅ coreRelativeShifted X Z e := Iso.refl _

@[instance_reducible] def canonicalCoreRelativeCommShift :
    (canonicalCoreRelative X Z e).CommShift ℤ :=
  coreRelativeCommShift X Z e (cylinderCore_preserves X Z e)
    (testPush (TopCat.ofHom (cylinderSlice e 0)))
    (testPush (TopCat.ofHom (cylinderSlice e 1))) (Iso.refl _) (Iso.refl _)

theorem canonicalCoreRelativeIsTriangulated :
    letI := canonicalCoreRelativeCommShift X Z e
    (canonicalCoreRelative X Z e).IsTriangulated :=
  coreRelative_isTriangulated X Z e (cylinderCore_preserves X Z e)
    (testPush (TopCat.ofHom (cylinderSlice e 0)))
    (testPush (TopCat.ofHom (cylinderSlice e 1))) (Iso.refl _) (Iso.refl _)

end
end Submission.Obl.hs304_compact_cylinder_neutral
