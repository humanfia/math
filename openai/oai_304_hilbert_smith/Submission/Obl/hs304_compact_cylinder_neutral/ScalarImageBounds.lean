import Submission.Obl.hs304_compact_cylinder_neutral.PointDualBounds
import Submission.Obl.hs304_compact_cylinder_neutral.DerivedLowerBounds
import Submission.Obl.hs304_compact_cylinder_neutral.PushToPointZero
import Submission.Obl.hs304_semialgebraic_sphere_duality.SingleTriangles

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_semialgebraic_sphere_duality
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance scalarBoundsDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance scalarBoundsTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance scalarBoundsPushShift {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).CommShift ℤ := by
  dsimp [derivedPush]
  infer_instance

/-- Proper duality and a normalized relative sheaf on a one-dimensional
source force positive cohomology of its actual point image to vanish. The
underlying ordinary sheaf image is the only vanishing input. -/
theorem pointImage_positiveCohomology_zero_of_relative
    (X : TestSpace) (q : X.top ⟶ TestSpace.point.top)
    (DX : Duality (TestCategory X.top))
    (DP : Duality (TestCategory TestSpace.point.top))
    (F : DualityFunctor DX DP)
    (α : F.functor ⋙ testInclusion TestSpace.point.top ≅ testInclusion X.top ⋙ derivedPush q)
    (x : TestCategory TestSpace.point.top)
    (xi : x.obj ≅ realConstantComplex TestSpace.point.top)
    (d : ℤ) (xd : DP.obj x ≅ x⟦-d⟧)
    (B : TestCategory X.top) (H : RealSheaf X.top)
    (eB : (DX.obj B).obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) (d - 1)).obj H)
    (hH : IsZero ((TopCat.Sheaf.pushforward (ModuleCat ℝ) q).obj H))
    (r : ℤ) (hr : 0 < r) :
    IsZero (cohomologySheaf TestSpace.point.top (F.functor.obj B).obj r) := by
  let J := DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0
  let R := derivedPush q
  let W := R.obj (J.obj H)
  haveI : W.IsGE 1 :=
    rightDerivedSingle_isGE_one_of_isZero (TopCat.Sheaf.pushforward (ModuleCat ℝ) q) H hH
  let e₀ : (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) (d - 1)).obj H ≅
      (J.obj H)⟦-(d - 1)⟧ :=
    (((DerivedCategory.Plus.singleFunctors (RealSheaf X.top)).shiftIso
      (-(d - 1)) (d - 1) 0 (by omega)).app H).symm
  let v : (DP.obj (F.functor.obj B)).obj ≅ W⟦-(d - 1)⟧ :=
    ((testInclusion TestSpace.point.top).mapIso (F.compare B)).symm ≪≫
      α.app (DX.obj B) ≪≫ R.mapIso eB ≪≫ R.mapIso e₀ ≪≫
      (R.commShiftIso (-(d - 1))).app (J.obj H)
  haveI : (W⟦-(d - 1)⟧).IsGE d :=
    DerivedCategory.Plus.TStructure.t.isGE_shift W 1 (-(d - 1)) d (by omega)
  haveI : (DP.obj (F.functor.obj B)).obj.IsGE d :=
    DerivedCategory.Plus.TStructure.t.isGE_of_iso v.symm d
  exact pointCohomology_zero_above_of_dual_isGE DP x xi d xd (F.functor.obj B) d r (by omega)

/-- The previous criterion applies directly to an interior-normalized dual
with zero boundary stalks, using its actual cohomology sheaf. -/
theorem pointImage_positiveCohomology_zero_of_interior
    (X : TestSpace) [PreconnectedSpace X.top] (q : X.top ⟶ TestSpace.point.top)
    (DX : Duality (TestCategory X.top))
    (DP : Duality (TestCategory TestSpace.point.top))
    (F : DualityFunctor DX DP)
    (α : F.functor ⋙ testInclusion TestSpace.point.top ≅ testInclusion X.top ⋙ derivedPush q)
    (x : TestCategory TestSpace.point.top)
    (xi : x.obj ≅ realConstantComplex TestSpace.point.top)
    (d : ℤ) (xd : DP.obj x ≅ x⟦-d⟧)
    (B : TestCategory X.top)
    (hc : ∀ s : ℤ, s ≠ d - 1 → IsZero (cohomologySheaf X.top (DX.obj B).obj s))
    (I : Opens X.top)
    (hi : InteriorIdentification X.top I (cohomologySheaf X.top (DX.obj B).obj (d - 1)))
    (z : X.top) (hz : z ∉ I) (r : ℤ) (hr : 0 < r) :
    IsZero (cohomologySheaf TestSpace.point.top (F.functor.obj B).obj r) := by
  obtain ⟨eB⟩ := plus_iso_single_of_homology (DX.obj B).obj (d - 1) hc
  exact pointImage_positiveCohomology_zero_of_relative X q DX DP F α x xi d xd B _ eB
    (interiorIdentification_pushToPoint_isZero q hi z hz) r hr

end
end Submission.Obl.hs304_compact_cylinder_neutral
