import Submission.Obl.hs304_compact_cylinder_neutral.CoreRelative

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance coreBoundaryDerived (Y : TopCat.{0}) : HasDerivedCategory (RealSheaf Y) := derivedChoice Y
local instance coreBoundaryTriangulated (Y : TopCat.{0}) : (testObjects Y).IsTriangulated :=
  testObjects_triangulated Y
local instance coreBoundaryIsoClosed (Y : TopCat.{0}) : (testObjects Y).IsClosedUnderIsomorphisms := by
  dsimp [testObjects]
  infer_instance
local instance coreBoundaryBiproducts (Y : TopCat.{0}) :
    PreservesBinaryBiproducts (testInclusion Y) :=
  preservesBinaryBiproducts_of_preservesBinaryProducts _

variable (X Z : TestSpace) (e : unitInterval × X.top ≃ₜ Z.top)
  (hH : testObjects X.top ≤ (testObjects Z.top).inverseImage (ambientCylinder X Z e))
  (F₀ F₁ : TestCategory X.top ⥤ TestCategory Z.top)
  (α₀ : F₀ ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e 0)
  (α₁ : F₁ ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e 1)

def coreBoundaryObjectIso (A : TestCategory X.top) :
    (testInclusion Z.top).obj (F₀.obj A ⊞ F₁.obj A) ≅
      (ambientBoundaryFunctor X Z e).obj A.obj :=
  (testInclusion Z.top).mapBiprod (F₀.obj A) (F₁.obj A) ≪≫
    biprod.mapIso (α₀.app A) (α₁.app A)

/-- The actual pair of endpoint evaluations, transported to the core. -/
def coreBoundaryEvaluation (A : TestCategory X.top) :
    (coreCylinder X Z e hH).obj A ⟶ F₀.obj A ⊞ F₁.obj A :=
  (testInclusion Z.top).preimage
    ((coreCylinderUnderlyingIso X Z e hH).hom.app A ≫
      (ambientBoundaryEvaluation X Z e A.obj) ≫
      (coreBoundaryObjectIso X Z e F₀ F₁ α₀ α₁ A).inv)

/-- The natural localization connecting map, transported to the core. -/
def coreBoundaryConnecting (A : TestCategory X.top) :
    F₀.obj A ⊞ F₁.obj A ⟶ (coreRelativeShift X Z e hH F₀ F₁ α₀ α₁).obj A :=
  (testInclusion Z.top).preimage
    ((coreBoundaryObjectIso X Z e F₀ F₁ α₀ α₁ A).hom ≫
      (ambientBoundaryConnectingNat X Z e).app A.obj ≫
      (coreRelativeShiftUnderlyingIso X Z e hH F₀ F₁ α₀ α₁).inv.app A)

/-- The rotation of the actual open counit, transported to the core. -/
def coreBoundaryLast (A : TestCategory X.top) :
    (coreRelativeShift X Z e hH F₀ F₁ α₀ α₁).obj A ⟶
      ((coreCylinder X Z e hH).obj A)⟦(1 : ℤ)⟧ :=
  (testInclusion Z.top).preimage
    ((coreRelativeShiftUnderlyingIso X Z e hH F₀ F₁ α₀ α₁).hom.app A ≫
      (-((shiftFunctor (Ambient Z.top) (1 : ℤ)).map
        ((relativeIntervalToCylinder X Z e).app A.obj))) ≫
      (shiftFunctor (Ambient Z.top) (1 : ℤ)).map
        ((coreCylinderUnderlyingIso X Z e hH).inv.app A) ≫
      ((testInclusion Z.top).commShiftIso (1 : ℤ)).inv.app ((coreCylinder X Z e hH).obj A))

/-- The actual cylinder boundary triangle lies in the literal core, for
any supplied endpoint functors with their underlying comparisons. -/
theorem coreBoundary_distinguished (A : TestCategory X.top) :
    Triangle.mk (coreBoundaryEvaluation X Z e hH F₀ F₁ α₀ α₁ A)
      (coreBoundaryConnecting X Z e hH F₀ F₁ α₀ α₁ A)
      (coreBoundaryLast X Z e hH F₀ F₁ α₀ α₁ A) ∈ distTriang (TestCategory Z.top) := by
  let T := Triangle.mk (coreBoundaryEvaluation X Z e hH F₀ F₁ α₀ α₁ A)
    (coreBoundaryConnecting X Z e hH F₀ F₁ α₀ α₁ A)
    (coreBoundaryLast X Z e hH F₀ F₁ α₀ α₁ A)
  let T' := Triangle.mk (ambientBoundaryEvaluation X Z e A.obj)
    ((ambientBoundaryConnectingNat X Z e).app A.obj)
    (-((shiftFunctor (Ambient Z.top) (1 : ℤ)).map
      ((relativeIntervalToCylinder X Z e).app A.obj)))
  have hT' : T' ∈ distTriang (Ambient Z.top) :=
    rot_of_distTriang _ (ambientBoundaryConnecting_distinguished X Z e A.obj)
  change (testInclusion Z.top).mapTriangle.obj T ∈ distTriang (Ambient Z.top)
  refine isomorphic_distinguished T' hT' _ ?_
  refine Triangle.isoMk _ _ ((coreCylinderUnderlyingIso X Z e hH).app A)
    (coreBoundaryObjectIso X Z e F₀ F₁ α₀ α₁ A)
    ((coreRelativeShiftUnderlyingIso X Z e hH F₀ F₁ α₀ α₁).app A) ?_ ?_ ?_
  · change (testInclusion Z.top).map (coreBoundaryEvaluation X Z e hH F₀ F₁ α₀ α₁ A) ≫ _ = _
    simp only [coreBoundaryEvaluation, Functor.map_preimage, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    rfl
  · change (testInclusion Z.top).map (coreBoundaryConnecting X Z e hH F₀ F₁ α₀ α₁ A) ≫ _ = _
    change (testInclusion Z.top).map (coreBoundaryConnecting X Z e hH F₀ F₁ α₀ α₁ A) ≫
      (coreRelativeShiftUnderlyingIso X Z e hH F₀ F₁ α₀ α₁).hom.app A =
        (coreBoundaryObjectIso X Z e F₀ F₁ α₀ α₁ A).hom ≫
          (ambientBoundaryConnectingNat X Z e).app A.obj
    simp only [coreBoundaryConnecting, Functor.map_preimage, Category.assoc,
      Iso.inv_hom_id_app, Category.comp_id]
    exact congrArg ((coreBoundaryObjectIso X Z e F₀ F₁ α₀ α₁ A).hom ≫ ·)
      (Category.comp_id ((ambientBoundaryConnectingNat X Z e).app A.obj))
  · change ((testInclusion Z.top).map (coreBoundaryLast X Z e hH F₀ F₁ α₀ α₁ A) ≫
      ((testInclusion Z.top).commShiftIso (1 : ℤ)).hom.app _) ≫
        (shiftFunctor (Ambient Z.top) (1 : ℤ)).map
          ((coreCylinderUnderlyingIso X Z e hH).hom.app A) = _
    change ((testInclusion Z.top).map (coreBoundaryLast X Z e hH F₀ F₁ α₀ α₁ A) ≫
      ((testInclusion Z.top).commShiftIso (1 : ℤ)).hom.app _) ≫
        (shiftFunctor (Ambient Z.top) (1 : ℤ)).map
          ((coreCylinderUnderlyingIso X Z e hH).hom.app A) =
      (coreRelativeShiftUnderlyingIso X Z e hH F₀ F₁ α₀ α₁).hom.app A ≫
        (-((shiftFunctor (Ambient Z.top) (1 : ℤ)).map
          ((relativeIntervalToCylinder X Z e).app A.obj)))
    simp only [coreBoundaryLast, Functor.map_preimage, Category.assoc]
    simp [coreCylinderUnderlyingIso]

end
end Submission.Obl.hs304_compact_cylinder_neutral
