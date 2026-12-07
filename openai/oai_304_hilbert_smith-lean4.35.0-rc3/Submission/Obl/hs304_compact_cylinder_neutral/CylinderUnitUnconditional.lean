import Submission.Obl.hs304_compact_cylinder_neutral.CylinderUnit
import Submission.Obl.hs304_compact_cylinder_neutral.AcyclicScalarUnit

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance cylinderUnitUnconditionalDerived (Y : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Y) := derivedChoice Y

/-- The actual cylinder projection unit is invertible on every object of
the fixed compact-source category. -/
theorem cylinder_unit_isIso (X Z : TestSpace) (e : unitInterval × X.top ≃ₜ Z.top)
    (A : TestCategory X.top) :
    IsIso ((ambientCylinderAdjunction X Z e).unit.app A.obj) := by
  let q : TopCat.of unitInterval ⟶ TestSpace.point.top :=
    TopCat.ofHom ⟨fun _ => ⟨0, Set.mem_singleton 0⟩, continuous_const⟩
  haveI := intervalScalarUnit q
  exact cylinder_unit_isIso_of_scalar q X Z e A

end
end Submission.Obl.hs304_compact_cylinder_neutral
