import Submission.Obl.hs304_compact_cylinder_neutral.UnitIsoLocus
import Submission.Obl.hs304_compact_cylinder_neutral.CylinderSheaves

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance cylinderUnitReductionDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- Actual projection-unit invertibility on the fixed core follows from
the literal compact-source generators. No shift-compatibility hypothesis
on the particular direct-image presentation is needed. -/
theorem cylinder_unit_isIso_of_generators (X Z : TestSpace)
    (e : unitInterval × X.top ≃ₜ Z.top)
    (h : ∀ A : Ambient X.top, generators X.top A →
      IsIso ((ambientCylinderAdjunction X Z e).unit.app A))
    (A : TestCategory X.top) :
    IsIso ((ambientCylinderAdjunction X Z e).unit.app A.obj) := by
  letI : (ambientCylinder X Z e).CommShift ℤ := by
    dsimp [ambientCylinder]
    infer_instance
  letI : (ambientCylinder X Z e).IsTriangulated := by
    dsimp [ambientCylinder]
    infer_instance
  exact adjunction_unit_isIso_on_envelope (ambientCylinderAdjunction X Z e)
    (generators X.top) h A.obj A.property

end
end Submission.Obl.hs304_compact_cylinder_neutral
