import Submission.Obl.hs304_compact_cylinder_neutral.CylinderTrace

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance coreRelativeDerived (Y : TopCat.{0}) : HasDerivedCategory (RealSheaf Y) := derivedChoice Y
local instance coreRelativeTriangulated (Y : TopCat.{0}) : (testObjects Y).IsTriangulated :=
  testObjects_triangulated Y
local instance coreRelativeIsoClosed (Y : TopCat.{0}) : (testObjects Y).IsClosedUnderIsomorphisms := by
  dsimp [testObjects]
  infer_instance

variable (X Z : TestSpace) (e : unitInterval × X.top ≃ₜ Z.top)

@[instance_reducible] def ambientRelativeCommShift : (ambientRelativeInterval X Z e).CommShift ℤ := by
  let G := Submission.Lib.HS304CompactSourceFunctors.ambientOpenRestriction Z
    (cylinderInterior X Z e) (cylinderInteriorInclusion X Z e)
    (cylinderInteriorInclusion_isOpenEmbedding X Z e)
  letI := ambientCylinderShift X Z e
  letI := G.commShift
  letI := ambientOpenExtensionShift Z (cylinderInterior X Z e)
    (cylinderInteriorInclusion X Z e) (cylinderInteriorInclusion_isOpenEmbedding X Z e)
  change (ambientCylinder X Z e ⋙ G.functor ⋙ ambientOpenExtension Z (cylinderInterior X Z e)
    (cylinderInteriorInclusion X Z e) (cylinderInteriorInclusion_isOpenEmbedding X Z e)).CommShift ℤ
  infer_instance

theorem ambientRelative_isTriangulated : letI := ambientRelativeCommShift X Z e
    (ambientRelativeInterval X Z e).IsTriangulated := by
  let G := Submission.Lib.HS304CompactSourceFunctors.ambientOpenRestriction Z
    (cylinderInterior X Z e) (cylinderInteriorInclusion X Z e)
    (cylinderInteriorInclusion_isOpenEmbedding X Z e)
  letI := ambientCylinderShift X Z e
  letI := G.commShift
  letI := ambientOpenExtensionShift Z (cylinderInterior X Z e)
    (cylinderInteriorInclusion X Z e) (cylinderInteriorInclusion_isOpenEmbedding X Z e)
  letI := ambientCylinderTriangulated X Z e
  letI : G.functor.IsTriangulated := ⟨G.distinguished⟩
  letI := ambientOpenExtensionTriangulated Z (cylinderInterior X Z e)
    (cylinderInteriorInclusion X Z e) (cylinderInteriorInclusion_isOpenEmbedding X Z e)
  change (ambientCylinder X Z e ⋙ G.functor ⋙ ambientOpenExtension Z (cylinderInterior X Z e)
    (cylinderInteriorInclusion X Z e) (cylinderInteriorInclusion_isOpenEmbedding X Z e)).IsTriangulated
  infer_instance

/-- The actual projection unit remains invertible after restriction through
any supplied underlying direct-image comparison. -/
def coreCylinderUnderlyingIso
    (hH : testObjects X.top ≤ (testObjects Z.top).inverseImage (ambientCylinder X Z e)) :
    coreCylinder X Z e hH ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientCylinder X Z e :=
  (testObjects Z.top).liftCompιIso (testInclusion X.top ⋙ ambientCylinder X Z e) _

theorem coreCylinder_unit_isIso
    (hH : testObjects X.top ≤ (testObjects Z.top).inverseImage (ambientCylinder X Z e))
    (Fp : TestCategory Z.top ⥤ TestCategory X.top)
    (αp : Fp ⋙ testInclusion X.top ≅ testInclusion Z.top ⋙ ambientProjectionPush X Z e)
    (A : TestCategory X.top) (hu : IsIso ((ambientCylinderAdjunction X Z e).unit.app A.obj)) :
    IsIso ((coreCylinderAdjunction X Z e hH Fp αp).unit.app A) := by
  letI := hu
  have hmap : IsIso ((testInclusion X.top).map
      ((coreCylinderAdjunction X Z e hH Fp αp).unit.app A)) := by
    rw [coreCylinderAdjunction, Adjunction.map_restrictFullyFaithful_unit_app]
    change IsIso ((ambientCylinderAdjunction X Z e).unit.app A.obj ≫
      (derivedPush (TopCat.ofHom (cylinderProjection e))).map
        (𝟙 ((ambientCylinder X Z e).obj A.obj)) ≫
      αp.inv.app ((coreCylinder X Z e hH).obj A))
    infer_instance
  exact isIso_of_reflects_iso _ (testInclusion X.top)

variable
  (hH : testObjects X.top ≤ (testObjects Z.top).inverseImage (ambientCylinder X Z e))
  (F₀ F₁ : TestCategory X.top ⥤ TestCategory Z.top)
  (α₀ : F₀ ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e 0)
  (α₁ : F₁ ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e 1)

include hH F₀ F₁ α₀ α₁

/-- The actual unshifted relative object has values in the fixed core. -/
theorem coreRelative_mem (A : TestCategory X.top) :
    testObjects Z.top ((ambientRelativeInterval X Z e).obj A.obj) :=
  ambientRelativeInterval_preserves_core X Z e hH F₀ F₁ α₀ α₁ A.obj A.property

/-- The core-valued relative interval before its cohomological shift. -/
def coreRelative : TestCategory X.top ⥤ TestCategory Z.top :=
  (testObjects Z.top).lift (testInclusion X.top ⋙ ambientRelativeInterval X Z e)
    (coreRelative_mem X Z e hH F₀ F₁ α₀ α₁)

@[instance_reducible] def coreRelativeCommShift :
    (coreRelative X Z e hH F₀ F₁ α₀ α₁).CommShift ℤ := by
  letI := ambientRelativeCommShift X Z e
  exact ObjectProperty.commShiftLift (testObjects Z.top)
    (testInclusion X.top ⋙ ambientRelativeInterval X Z e) _

theorem coreRelative_isTriangulated : letI := coreRelativeCommShift X Z e hH F₀ F₁ α₀ α₁
    (coreRelative X Z e hH F₀ F₁ α₀ α₁).IsTriangulated := by
  letI := ambientRelativeCommShift X Z e
  letI := ambientRelative_isTriangulated X Z e
  exact ObjectProperty.isTriangulated_lift (testObjects Z.top)
    (testInclusion X.top ⋙ ambientRelativeInterval X Z e) _

/-- The shifted core-valued relative interval. Its shift is used on objects;
triangulated orthogonality properties can be tested on the unshifted functor. -/
def coreRelativeShift : TestCategory X.top ⥤ TestCategory Z.top :=
  coreRelative X Z e hH F₀ F₁ α₀ α₁ ⋙ shiftFunctor (TestCategory Z.top) (1 : ℤ)

def coreRelativeShiftUnderlyingIso :
    coreRelativeShift X Z e hH F₀ F₁ α₀ α₁ ⋙ testInclusion Z.top ≅
      testInclusion X.top ⋙ ambientRelativeInterval X Z e ⋙ shiftFunctor (Ambient Z.top) (1 : ℤ) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (coreRelative X Z e hH F₀ F₁ α₀ α₁)
      ((testInclusion Z.top).commShiftIso (1 : ℤ)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((testObjects Z.top).liftCompιIso
      (testInclusion X.top ⋙ ambientRelativeInterval X Z e) _)
      (shiftFunctor (Ambient Z.top) (1 : ℤ)) ≪≫
    Functor.associator _ _ _

/-- The actual natural projected trace lifts through the fully faithful core
inclusion for any specified underlying projection pushforward comparison. -/
def coreRelativeProjectionTraceIso
    (Fp : TestCategory Z.top ⥤ TestCategory X.top)
    (αp : Fp ⋙ testInclusion X.top ≅ testInclusion Z.top ⋙ ambientProjectionPush X Z e)
    (hu : ∀ A : TestCategory X.top, IsIso ((ambientCylinderAdjunction X Z e).unit.app A.obj)) :
    coreRelativeShift X Z e hH F₀ F₁ α₀ α₁ ⋙ Fp ≅ 𝟭 (TestCategory X.top) := by
  let J := coreRelativeShift X Z e hH F₀ F₁ α₀ α₁
  let γ : (J ⋙ Fp) ⋙ testInclusion X.top ≅ (𝟭 (TestCategory X.top)) ⋙ testInclusion X.top :=
    Functor.associator J Fp (testInclusion X.top) ≪≫
      Functor.isoWhiskerLeft J αp ≪≫
      (Functor.associator J (testInclusion Z.top) (ambientProjectionPush X Z e)).symm ≪≫
      Functor.isoWhiskerRight (coreRelativeShiftUnderlyingIso X Z e hH F₀ F₁ α₀ α₁)
        (ambientProjectionPush X Z e) ≪≫
      cylinderProjectedTraceIso X Z e hu ≪≫ (Functor.leftUnitor (testInclusion X.top)).symm
  exact Functor.fullyFaithfulCancelRight (testInclusion X.top) γ

end
end Submission.Obl.hs304_compact_cylinder_neutral
