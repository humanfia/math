import Submission.Obl.hs304_compact_cylinder_neutral.ScalarImageBounds
import Submission.Obl.hs304_semialgebraic_sphere_duality.BallDual

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits TopologicalSpace Metric
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_semialgebraic_sphere_duality
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance scalarBallDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance scalarBallTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance scalarBallOnePreconnected : PreconnectedSpace (TestSpace.closedBall 1).top := by
  change PreconnectedSpace ↥(closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
  exact Subtype.preconnectedSpace (convex_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).isPreconnected

/-- The scalar derived image of the closed one-ball is concentrated in degree
zero, using only the actual normalized point and ball dualities and the
specified proper push. This uses no homotopy-invariance hypothesis. -/
theorem ballOne_constantPointImage_cohomology_zero
    (q : (TestSpace.closedBall 1).top ⟶ TestSpace.point.top)
    (DB : Duality (TestCategory (TestSpace.closedBall 1).top))
    (DP : Duality (TestCategory TestSpace.point.top))
    (F : DualityFunctor DB DP)
    (α : F.functor ⋙ testInclusion TestSpace.point.top ≅
      testInclusion (TestSpace.closedBall 1).top ⋙ derivedPush q)
    (x : TestCategory TestSpace.point.top)
    (xi : x.obj ≅ realConstantComplex TestSpace.point.top)
    (d : ℤ) (xd : DP.obj x ≅ x⟦-d⟧)
    (B : TestCategory (TestSpace.closedBall 1).top)
    (bi : B.obj ≅ realConstantComplex (TestSpace.closedBall 1).top)
    (hc : ∀ s : ℤ, s ≠ d - 1 →
      IsZero (cohomologySheaf (TestSpace.closedBall 1).top (DB.obj B).obj s))
    (hi : Nonempty (onBallInterior 1
      (cohomologySheaf (TestSpace.closedBall 1).top (DB.obj B).obj (d - 1)) ≅
        onBallInterior 1 (realConstant (TestSpace.closedBall 1).top)))
    (hb : ∀ z : (TestSpace.closedBall 1).top,
      z.val ∈ sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 →
      IsZero (sheafStalk (TestSpace.closedBall 1).top
        (cohomologySheaf (TestSpace.closedBall 1).top (DB.obj B).obj (d - 1)) z))
    (r : ℤ) (hr : r ≠ 0) :
    IsZero (cohomologySheaf TestSpace.point.top
      ((derivedPush q).obj (realConstantComplex (TestSpace.closedBall 1).top)) r) := by
  let X := TestSpace.closedBall 1
  let H := cohomologySheaf X.top (DB.obj B).obj (d - 1)
  let D : InteriorIdentification X.top (ballInteriorOpen 1) H :=
    { iso := hi.some ≪≫ Functor.isoWhiskerLeft (Over.forget (ballInteriorOpen 1)).op
        ((sheafToPresheaf _ _).mapIso (realConstantLCIso X.top))
      boundary z hz := hb z ((not_mem_ballInterior_iff 1 z).mp hz) }
  let u : (F.functor.obj B).obj ≅ (derivedPush q).obj (realConstantComplex X.top) :=
    α.app B ≪≫ (derivedPush q).mapIso bi
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · haveI : ((derivedPush q).obj (realConstantComplex X.top)).IsGE 0 :=
      rightDerivedSingle_isGE_zero (TopCat.Sheaf.pushforward (ModuleCat ℝ) q) (realConstant X.top)
    exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 r hneg
  · let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hv : ‖v‖ = 1 := by simp [v]
    let z : X.top := ⟨v, by change dist v 0 ≤ 1; simp [dist_zero_right, hv]⟩
    have hz : z ∉ ballInteriorOpen 1 :=
      (not_mem_ballInterior_iff 1 z).mpr (by
        change dist v 0 = 1
        simp [dist_zero_right, hv])
    exact (pointImage_positiveCohomology_zero_of_interior X q DB DP F α x xi d xd B hc
      (ballInteriorOpen 1) D z hz r hpos).of_iso
        ((DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) r).mapIso u.symm)

end
end Submission.Obl.hs304_compact_cylinder_neutral
