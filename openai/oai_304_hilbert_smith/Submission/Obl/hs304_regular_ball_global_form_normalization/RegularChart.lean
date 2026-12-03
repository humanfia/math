import Submission.Obl.hs304_regular_ball_middle_duality.TestTransport
import Submission.Obl.hs304_semialgebraic_regular_thick_closure.Regularity
import Submission.Obl.hs304_semialgebraic_regular_thick_closure.Conversion

/-! The frozen sheaf regularity hypothesis implies actual local regularity. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304RegularLocalWitt
open Submission.Obl.hs304_semialgebraic_regular_thick_closure

noncomputable section

local instance regularChartDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance regularChartTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance regularChartLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

/-- The actual restricted object has bounded finite constant cohomology
in the section-and-stalk regularity predicate used by local formality. -/
theorem regularOn_restriction_regOn {j : ℕ} (T : Geometry j)
    (U : TestSpace) (k : C(U.top, (TestSpace.sphere (2 * j + 3)).top))
    (hk : Topology.IsOpenEmbedding k)
    (A : TestCategory (TestSpace.sphere (2 * j + 3)).top)
    (hA : RegularOn k hk A.obj) :
    RegOn ((restriction T U k hk).functor.obj A).obj ⊤ := by
  obtain ⟨a, b, hab⟩ := (T.localData U).bounded ((restriction T U k hk).functor.obj A)
  have hf := Submission.Obl.hs304_regular_ball_middle_duality.testRestriction_regular
    T U k hk A hA.2
  refine ⟨⟨a, b, fun r hr x _ => stalk_subsingleton_of_isZero (hab r hr) x⟩, ?_⟩
  intro r
  obtain ⟨V, ⟨eV⟩⟩ := hf r
  have : Module.Finite ℝ ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj V) :=
    V.property
  exact (isConstOn_constSheaf
    ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj V)).ofIso eV.symm

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
