import Submission.Obl.hs304_compact_cylinder_neutral.CylinderTopology
import Submission.Lib.HS304DerivedSheaves.DerivedPullback
import Submission.Lib.HS304DerivedSheaves.DerivedAdjunction
import Submission.Lib.HS304CompactSourceFunctors.OpenRestriction
import Mathlib.CategoryTheory.Adjunction.Restrict

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance cylinderSheafDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

variable (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)

/-- The ordinary extension functor with the fixed ambient sheaf categories. -/
def cylinderSheafExtension : RealSheaf U.top ⥤ RealSheaf X.top :=
  openExtensionByZero ℝ (TopCat.ofHom i) hi

local instance cylinderOpenExtensionAdjoint :
    (cylinderSheafExtension X U i hi).IsLeftAdjoint :=
  (openExtensionRestrictionAdjunction ℝ (TopCat.ofHom i) hi).isLeftAdjoint

local instance cylinderOpenExtensionLimits :
    PreservesFiniteLimits (cylinderSheafExtension X U i hi) :=
  openExtensionByZero_preservesFiniteLimits ℝ (TopCat.ofHom i) hi

local instance cylinderOpenExtensionAdditive :
    (cylinderSheafExtension X U i hi).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance cylinderOpenExtensionExact :
    (cylinderSheafExtension X U i hi).PreservesHomology :=
  openExtensionByZero_exact ℝ (TopCat.ofHom i) hi

local instance cylinderRestrictionAdditive : (hi.sheafPullback (ModuleCat.{0} ℝ)).Additive where
  map_add := by intros; rfl

local instance cylinderNaiveRestrictionAdditive : (openSheafRestriction i hi).Additive :=
  openRestrictionAdditive i hi

/-- The actual exact derived extension by zero on an open test subspace. -/
def ambientOpenExtension : Ambient U.top ⥤ Ambient X.top :=
  (cylinderSheafExtension X U i hi).rightDerivedFunctorPlus

local instance ambientOpenExtensionAdditive : (ambientOpenExtension X U i hi).Additive := by
  dsimp [ambientOpenExtension]
  infer_instance

local instance ambientOpenExtensionShift : (ambientOpenExtension X U i hi).CommShift ℤ := by
  dsimp [ambientOpenExtension]
  infer_instance

local instance ambientOpenExtensionTriangulated :
    (ambientOpenExtension X U i hi).IsTriangulated := by
  dsimp [ambientOpenExtension]
  infer_instance

/-- Extension and restriction retain their actual derived adjunction. -/
def ambientOpenExtensionAdjunction : ambientOpenExtension X U i hi ⊣
    (Submission.Lib.HS304CompactSourceFunctors.ambientOpenRestriction X U i hi).functor :=
  Submission.Lib.HS304DerivedSheaves.exactDerivedAdjunction
    (show cylinderSheafExtension X U i hi ⊣ openSheafRestriction i hi from
      openExtensionRestrictionAdjunction ℝ (TopCat.ofHom i) hi)

variable (Z : TestSpace) (e : unitInterval × X.top ≃ₜ Z.top)

/-- Actual inverse image along the cylinder projection, in the ambient category. -/
def ambientCylinder : Ambient X.top ⥤ Ambient Z.top :=
  Submission.Lib.HS304DerivedSheaves.derivedPullback (TopCat.ofHom (cylinderProjection e))

local instance ambientCylinderAdditive : (ambientCylinder X Z e).Additive := by
  dsimp [ambientCylinder]
  infer_instance

local instance ambientCylinderShift : (ambientCylinder X Z e).CommShift ℤ := by
  dsimp [ambientCylinder]
  infer_instance

local instance ambientCylinderTriangulated : (ambientCylinder X Z e).IsTriangulated := by
  dsimp [ambientCylinder]
  infer_instance

/-- The projection inverse image has its actual direct-image right adjoint. -/
def ambientCylinderAdjunction : ambientCylinder X Z e ⊣
    derivedPush (TopCat.ofHom (cylinderProjection e)) :=
  Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction
    (TopCat.ofHom (cylinderProjection e))

local instance cylinderCoreTriangulated (Y : TopCat.{0}) : (testObjects Y).IsTriangulated :=
  testObjects_triangulated Y

/-- For the fixed thick core it suffices to check the actual projection
inverse image on its compact-polyhedron generators. -/
theorem cylinderCore_preserves_of_generators
    (h : generators X.top ≤ (testObjects Z.top).inverseImage (ambientCylinder X Z e)) :
    testObjects X.top ≤ (testObjects Z.top).inverseImage (ambientCylinder X Z e) := by
  let : (testObjects Z.top).IsStableUnderRetracts := by
    dsimp [testObjects]
    infer_instance
  let : ((testObjects Z.top).inverseImage (ambientCylinder X Z e)).IsStableUnderRetracts :=
    ⟨fun r hr => (testObjects Z.top).prop_of_retract (r.map (ambientCylinder X Z e)) hr⟩
  exact (ObjectProperty.triangEnvelope_le_iff _).2 h

/-- Restrict the actual cylinder inverse image whenever its values lie in
the fixed core. The underlying ambient functor is unchanged. -/
def coreCylinder
    (h : testObjects X.top ≤ (testObjects Z.top).inverseImage (ambientCylinder X Z e)) :
    TestCategory X.top ⥤ TestCategory Z.top :=
  (testObjects Z.top).lift (testInclusion X.top ⋙ ambientCylinder X Z e)
    (fun A => h A.obj A.property)

/-- The restricted cylinder operation has the ambient shift comparison. -/
@[instance_reducible] def coreCylinderCommShift
    (h : testObjects X.top ≤ (testObjects Z.top).inverseImage (ambientCylinder X Z e)) :
    (coreCylinder X Z e h).CommShift ℤ :=
  ObjectProperty.commShiftLift (testObjects Z.top)
    (testInclusion X.top ⋙ ambientCylinder X Z e) _

/-- Its distinguished triangles are those of the actual ambient inverse image. -/
theorem coreCylinder_distinguished
    (h : testObjects X.top ≤ (testObjects Z.top).inverseImage (ambientCylinder X Z e))
    (T : Triangle (TestCategory X.top)) (hT : T ∈ distTriang (TestCategory X.top)) :
    letI := coreCylinderCommShift X Z e h
    (coreCylinder X Z e h).mapTriangle.obj T ∈ distTriang (TestCategory Z.top) := by
  let := coreCylinderCommShift X Z e h
  let : (coreCylinder X Z e h).IsTriangulated :=
    ObjectProperty.isTriangulated_lift (testObjects Z.top)
      (testInclusion X.top ⋙ ambientCylinder X Z e) _
  exact Functor.map_distinguished _ T hT

/-- Restriction of the actual ambient adjunction to the fixed full cores,
allowing the given pushforward's specified underlying comparison. -/
def coreCylinderAdjunction
    (h : testObjects X.top ≤ (testObjects Z.top).inverseImage (ambientCylinder X Z e))
    (F : TestCategory Z.top ⥤ TestCategory X.top)
    (α : F ⋙ testInclusion X.top ≅ testInclusion Z.top ⋙
      derivedPush (TopCat.ofHom (cylinderProjection e))) : coreCylinder X Z e h ⊣ F :=
  (ambientCylinderAdjunction X Z e).restrictFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful (testInclusion X.top))
    (Functor.FullyFaithful.ofFullyFaithful (testInclusion Z.top)) (Iso.refl _) α.symm

/-- The actual relative interval operation `j_! j^* p^*`, before restriction
of its values to the compact-source core. -/
def ambientRelativeInterval : Ambient X.top ⥤ Ambient Z.top :=
  ambientCylinder X Z e ⋙
    (Submission.Lib.HS304CompactSourceFunctors.ambientOpenRestriction Z (cylinderInterior X Z e)
      (cylinderInteriorInclusion X Z e) (cylinderInteriorInclusion_isOpenEmbedding X Z e)).functor ⋙
    ambientOpenExtension Z (cylinderInterior X Z e)
      (cylinderInteriorInclusion X Z e) (cylinderInteriorInclusion_isOpenEmbedding X Z e)

/-- Its map to the full cylinder operation is the actual open-adjunction counit. -/
def relativeIntervalToCylinder : ambientRelativeInterval X Z e ⟶ ambientCylinder X Z e :=
  Functor.whiskerLeft (ambientCylinder X Z e)
    (ambientOpenExtensionAdjunction Z (cylinderInterior X Z e)
      (cylinderInteriorInclusion X Z e) (cylinderInteriorInclusion_isOpenEmbedding X Z e)).counit ≫
    (ambientCylinder X Z e).rightUnitor.hom

end

end Submission.Obl.hs304_compact_cylinder_neutral
