-- Adapted from: here:o164
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304DerivedSheaves.SheafComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304CompactSourceFunctors

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance testPushDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance testPushTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance testPushRetracts (X : TopCat.{0}) : (testObjects X).IsStableUnderRetracts := by
  dsimp [testObjects]
  infer_instance

local instance testPushAmbientAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).Additive := by
  dsimp [derivedPush]
  infer_instance

local instance testPushAmbientShift {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).CommShift ℤ := by
  dsimp [derivedPush]
  infer_instance

local instance testPushAmbientTriangulated {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).IsTriangulated := by
  dsimp [derivedPush]
  infer_instance

/-- Composition of actual direct images preserves the geometric generators. -/
theorem derivedPush_generators {X Y : TopCat.{0}} (f : X ⟶ Y) :
    generators X ≤ (testObjects Y).inverseImage (derivedPush f) := by
  intro A hA
  change testObjects Y ((derivedPush f).obj A)
  rcases hA with rfl | ⟨N, K, hK, g, ⟨e⟩⟩
  · exact (testObjects Y).prop_of_isZero ((derivedPush f).map_isZero (isZero_zero _))
  · apply (generators Y).le_triangEnvelope
    refine Or.inr ⟨N, K, hK, f.hom.comp g, ⟨?_⟩⟩
    exact (derivedPush f).mapIso e ≪≫
      (Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso
        (R := ℝ) (TopCat.ofHom g) f).symm.app _

/-- The fixed thick category is preserved by the actual derived direct image. -/
theorem derivedPush_testObjects {X Y : TopCat.{0}} (f : X ⟶ Y) :
    testObjects X ≤ (testObjects Y).inverseImage (derivedPush f) := by
  letI : ((testObjects Y).inverseImage (derivedPush f)).IsStableUnderRetracts :=
    ⟨fun r h => (testObjects Y).prop_of_retract (r.map (derivedPush f)) h⟩
  exact (ObjectProperty.triangEnvelope_le_iff _).2 (derivedPush_generators f)

/-- Direct image on the fixed full subcategories, with its literal ambient image. -/
def testPush {X Y : TopCat.{0}} (f : X ⟶ Y) : TestCategory X ⥤ TestCategory Y :=
  (testObjects Y).lift (testInclusion X ⋙ derivedPush f)
    (fun A => derivedPush_testObjects f A.obj A.property)

def testPushUnderlying {X Y : TopCat.{0}} (f : X ⟶ Y) :
    testPush f ⋙ testInclusion Y ≅ testInclusion X ⋙ derivedPush f := Iso.refl _

theorem testPush_additive {X Y : TopCat.{0}} (f : X ⟶ Y) : (testPush f).Additive := by
  constructor
  intro A B a b
  apply ObjectProperty.hom_ext
  exact Functor.map_add (derivedPush f)

@[instance_reducible] def testPushCommShift {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (testPush f).CommShift ℤ := by
  exact ObjectProperty.commShiftLift (testObjects Y)
    (testInclusion X ⋙ derivedPush f) _

local instance testPushShiftInst {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (testPush f).CommShift ℤ := testPushCommShift f

theorem testPush_distinguished {X Y : TopCat.{0}} (f : X ⟶ Y)
    (T : Triangle (TestCategory X)) (hT : T ∈ distTriang (TestCategory X)) :
    (testPush f).mapTriangle.obj T ∈ distTriang (TestCategory Y) := by
  haveI : (testPush f).IsTriangulated := by
    exact ObjectProperty.isTriangulated_lift (testObjects Y)
      (testInclusion X ⋙ derivedPush f) _
  apply Functor.map_distinguished
  exact hT

/-- The identity comparison is inherited from the actual derived direct image. -/
def testPushIdentity (X : TopCat.{0}) : testPush (𝟙 X) ≅ 𝟭 (TestCategory X) :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk (testObjects X)
    ((Submission.Lib.HS304DerivedSheaves.derivedPushforwardIdIso (R := ℝ)).app A.obj)) (by
      intro A B a
      apply ObjectProperty.hom_ext
      exact (Submission.Lib.HS304DerivedSheaves.derivedPushforwardIdIso
        (R := ℝ)).hom.naturality a.hom)

/-- The composition comparison is inherited from the actual derived direct images. -/
def testPushComposition {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    testPush f ⋙ testPush g ≅ testPush (f ≫ g) :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk (testObjects Z)
    ((Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso
      (R := ℝ) f g).symm.app A.obj)) (by
      intro A B a
      apply ObjectProperty.hom_ext
      exact (Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso
        (R := ℝ) f g).inv.naturality a.hom)

end

end Submission.Lib.HS304CompactSourceFunctors
