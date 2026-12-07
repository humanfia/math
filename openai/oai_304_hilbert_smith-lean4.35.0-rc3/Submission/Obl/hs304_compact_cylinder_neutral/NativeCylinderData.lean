import Submission.Obl.hs304_compact_cylinder_neutral.CoreCylinderData
import Submission.Obl.hs304_compact_cylinder_neutral.CoreRelativeInterval
import Submission.Obl.hs304_compact_cylinder_neutral.CanonicalDualAdjunction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

local instance nativeCylinderDataDerived (Y : TopCat.{0}) : HasDerivedCategory (RealSheaf Y) :=
  derivedChoice Y
local instance nativeCylinderDataTriangulated (Y : TopCat.{0}) :
    (testObjects Y).IsTriangulated := testObjects_triangulated Y

/-- The native proper-duality functor supplies the right adjoint; normalized
orthogonality and the proved actual unit supply the complete cylinder data. -/
def nativeCylinderData (X Z : TestSpace) (e : unitInterval × X.top ≃ₜ Z.top)
    {D : Duality (TestCategory X.top)} {E : Duality (TestCategory Z.top)}
    (F₀ F₁ : ExactDualityFunctor D E) (P : ExactDualityFunctor E D)
    (α₀ : F₀.functor ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e 0)
    (α₁ : F₁.functor ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e 1)
    (αp : P.functor ⋙ testInclusion X.top ≅ testInclusion Z.top ⋙ ambientProjectionPush X Z e)
    (hu : ∀ A : TestCategory X.top, IsIso ((ambientCylinderAdjunction X Z e).unit.app A.obj))
    (hJ : ∀ A : TestCategory X.top, kernelRightOrthogonal P.functor
      ((coreRelativeShifted X Z e).obj A)) :
    AbstractCylinder.CylinderData F₀.functor F₁.functor P.functor := by
  let H := coreCylinder X Z e (cylinderCore_preserves X Z e)
  let a := coreCylinderAdjunction X Z e (cylinderCore_preserves X Z e) P.functor αp
  let b := canonicalDualAdjunction (parentFunctor P.toDualityFunctor) H a
  letI := P.commShift
  letI : P.functor.IsTriangulated := ⟨P.distinguished⟩
  exact coreCylinderDataOfOrthogonal X Z e (cylinderCore_preserves X Z e)
    F₀.functor F₁.functor α₀ α₁ P.functor αp _ b hu hJ

end
end Submission.Obl.hs304_compact_cylinder_neutral
