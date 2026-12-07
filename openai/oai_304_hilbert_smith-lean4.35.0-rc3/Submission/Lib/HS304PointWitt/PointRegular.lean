-- Adapted from: here:o165
-- Point-category development by x0613 and x0723 in this LOT tree.
import Submission.Lib.HS304PointWitt.PointCohomology
import Submission.Lib.HS304RegularLocalWitt

/-!
# Point test objects have bounded finite constant cohomology
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304PointWitt

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance prDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance prTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

variable {X : TopCat.{0}} [Subsingleton X]

/-- Evaluation at the top open is fully faithful on a subsingleton space. -/
def pointSectionsFullyFaithful :
    ((sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj (op ⊤)).FullyFaithful where
  preimage f := PointSheaf.homOfTop _ _ f
  map_preimage f := PointSheaf.homOfTop_app_top _ _ f
  preimage_map f := PointSheaf.hom_ext_top (PointSheaf.homOfTop_app_top _ _ _)

/-- Every point sheaf is the actual constant sheaf on its coefficient module.
The isomorphism is the inverse of the sheafification-adjunction counit. -/
def pointSheafConstantIso (F : RealSheaf X) : F ≅
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj
      (F.obj.obj (op ⊤)) := by
  let S := (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj (op ⊤)
  letI : S.Full := pointSectionsFullyFaithful.full
  letI : S.Faithful := pointSectionsFullyFaithful.faithful
  let adj := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)
    (isTerminalTop (α := TopologicalSpace.Opens X))
  exact (asIso (adj.counit.app F)).symm

omit [Subsingleton X] in
/-- The point category of every supplied geometry consists of bounded
complexes with finite constant cohomology. -/
theorem geometry_point_regular {j : ℕ} (T : Geometry j)
    (A : TestCategory TestSpace.point.top) :
    Submission.Lib.HS304RegularLocalWitt.Regular TestSpace.point A.obj := by
  letI := point_subsingleton
  refine ⟨(T.localData TestSpace.point).bounded
    ⟨A.obj, (T.localData TestSpace.point).containsTest _ A.property⟩, ?_⟩
  intro r
  let G := cohomologySheaf TestSpace.point.top A.obj r
  letI : Module.Finite ℝ (G.obj.obj (op ⊤)) := geometry_point_cohomology_finite T A r
  exact ⟨FGModuleCat.of ℝ (G.obj.obj (op ⊤)), ⟨pointSheafConstantIso G⟩⟩

end
end Submission.Lib.HS304PointWitt
