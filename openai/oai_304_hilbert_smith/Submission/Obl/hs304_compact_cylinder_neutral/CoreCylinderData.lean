import Submission.Obl.hs304_compact_cylinder_neutral.CoreEndpoint
import Submission.Obl.hs304_compact_cylinder_neutral.ProjectedBoundaryData
import Submission.Obl.hs304_compact_cylinder_neutral.CoreRelativeInterval
import Submission.Obl.hs304_compact_cylinder_neutral.CanonicalDualAdjunction
import Submission.Lib.HS304WittBridge

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

local instance coreCylinderDataDerived (Y : TopCat.{0}) : HasDerivedCategory (RealSheaf Y) := derivedChoice Y
local instance coreCylinderDataTriangulated (Y : TopCat.{0}) : (testObjects Y).IsTriangulated :=
  testObjects_triangulated Y

/-- The remaining geometric inputs for the actual neutral-cylinder theorem
are precisely invertibility of the actual projection unit and orthogonality
of the shifted relative interval to the projection kernel. -/
def coreCylinderDataOfOrthogonal (X Z : TestSpace) (e : unitInterval × X.top ≃ₜ Z.top)
    (hH : testObjects X.top ≤ (testObjects Z.top).inverseImage (ambientCylinder X Z e))
    (F₀ F₁ : TestCategory X.top ⥤ TestCategory Z.top)
    (α₀ : F₀ ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e 0)
    (α₁ : F₁ ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e 1)
    (P : TestCategory Z.top ⥤ TestCategory X.top) [P.CommShift ℤ] [P.IsTriangulated]
    (αp : P ⋙ testInclusion X.top ≅ testInclusion Z.top ⋙ ambientProjectionPush X Z e)
    (R : TestCategory X.top ⥤ TestCategory Z.top) (b : P ⊣ R)
    (hu : ∀ A : TestCategory X.top, IsIso ((ambientCylinderAdjunction X Z e).unit.app A.obj))
    (hJ : ∀ A : TestCategory X.top, kernelRightOrthogonal P
      ((coreRelativeShift X Z e hH F₀ F₁ α₀ α₁).obj A)) :
    AbstractCylinder.CylinderData F₀ F₁ P :=
  AbstractCylinder.CylinderData.ofProjectedBoundary F₀ F₁ P
    (coreCylinder X Z e hH) (coreCylinderAdjunction X Z e hH P αp)
    (fun A => coreCylinder_unit_isIso X Z e hH P αp A (hu A)) R b
    (coreEndpointProjectionIso X Z e hH P αp 0 F₀ α₀)
    (coreEndpointProjectionIso X Z e hH P αp 1 F₁ α₁)
    (coreRelativeShift X Z e hH F₀ F₁ α₀ α₁).obj
    (coreBoundaryEvaluation X Z e hH F₀ F₁ α₀ α₁)
    (coreBoundaryConnecting X Z e hH F₀ F₁ α₀ α₁)
    (coreBoundaryLast X Z e hH F₀ F₁ α₀ α₁)
    (fun A => by
      rw [coreBoundaryEvaluation_fst]
      exact coreEndpointProjectionIso_unit X Z e hH P αp 0 F₀ α₀ A)
    (fun A => by
      rw [coreBoundaryEvaluation_snd]
      exact coreEndpointProjectionIso_unit X Z e hH P αp 1 F₁ α₁ A)
    (coreBoundary_distinguished X Z e hH F₀ F₁ α₀ α₁) hJ

/-- The canonical relative geometry and the supplied exact duality push
provide the right adjunction used in the complete cylinder construction. -/
def coreCylinderDataOfCanonicalOrthogonal (X Z : TestSpace)
    (e : unitInterval × X.top ≃ₜ Z.top)
    (D : Duality (TestCategory X.top)) (E : Duality (TestCategory Z.top))
    (P : ExactDualityFunctor E D)
    (F₀ F₁ : TestCategory X.top ⥤ TestCategory Z.top)
    (α₀ : F₀ ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e 0)
    (α₁ : F₁ ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e 1)
    (αp : P.functor ⋙ testInclusion X.top ≅ testInclusion Z.top ⋙ ambientProjectionPush X Z e)
    (hu : ∀ A : TestCategory X.top, IsIso ((ambientCylinderAdjunction X Z e).unit.app A.obj))
    (hJ : ∀ A : TestCategory X.top, kernelRightOrthogonal P.functor
      ((coreRelativeShifted X Z e).obj A)) :
    AbstractCylinder.CylinderData F₀ F₁ P.functor := by
  letI := P.commShift
  letI : P.functor.IsTriangulated := ⟨P.distinguished⟩
  let hH := cylinderCore_preserves X Z e
  let H := coreCylinder X Z e hH
  let a := coreCylinderAdjunction X Z e hH P.functor αp
  let b := canonicalDualAdjunction (parentFunctor P.toDualityFunctor) H a
  exact coreCylinderDataOfOrthogonal X Z e hH F₀ F₁ α₀ α₁ P.functor αp _ b hu hJ

end
end Submission.Obl.hs304_compact_cylinder_neutral
