import Submission.Obl.hs304_local_point_ball_models.RestrictionStalk
import Submission.Obl.hs304_local_point_ball_models.InteriorCharts

set_option autoImplicit false
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_point_ball_models

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance interiorTransportChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance interiorTransportLocalTriangulated {X : TestSpace} (D : LocalCategoryData X) :
    D.objects.IsTriangulated := D.triangulated

/-- Every interior dual stalk, in every degree, is an origin stalk for a local
actual constant on full Euclidean space. The same local model works in all degrees. -/
def ballInteriorEuclideanDualModel {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) (n : ℕ) (A : LocalCategory (L (TestSpace.closedBall n)))
    (ai : A.obj ≅ realConstantComplex (TestSpace.closedBall n).top)
    (z : (TestSpace.closedBall n).top) (hz : z.val ∈ Metric.ball 0 1) :
    Σ' C : LocalCategory (L (TestSpace.euclideanOpen n ⊤)),
      (C.obj ≅ realConstantComplex (TestSpace.euclideanOpen n ⊤).top) ×
        (∀ r : ℤ, sheafStalk (TestSpace.closedBall n).top
          (cohomologySheaf (TestSpace.closedBall n).top ((M.duality (TestSpace.closedBall n)).obj A).obj r) z ≅
          sheafStalk (TestSpace.euclideanOpen n ⊤).top
            (cohomologySheaf (TestSpace.euclideanOpen n ⊤).top
              ((M.duality (TestSpace.euclideanOpen n ⊤)).obj C).obj r) ⟨0, trivial⟩) := by
  let X := TestSpace.closedBall n
  let U := ballInteriorEuclideanTest n
  let Y := TestSpace.euclideanOpen n ⊤
  let w : U.top := ⟨z.val, hz⟩
  let i := ballInteriorInclusion n
  have hi : Topology.IsOpenEmbedding i := ballInteriorInclusion_isOpenEmbedding n
  let B := (M.restrict X U i hi).functor.obj A
  let bi : B.obj ≅ realConstantComplex U.top := localRestrictionRealConstantIso M X U i hi A ai
  let h : U.top ≃ₜ Y.top := centeredInteriorEuclideanHomeomorph n w
  have hp : IsProperMap (h : C(U.top, Y.top)) := h.isProperMap
  let C := (M.proper U Y (h : C(U.top, Y.top)) hp).functor.obj B
  letI : IsIso (canonicalConstantPush (TopCat.ofHom (h : C(U.top, Y.top)))) :=
    M.homeoConstantIso U Y h
  let ci : C.obj ≅ realConstantComplex Y.top :=
    (M.properUnderlying U Y (h : C(U.top, Y.top)) hp).app B ≪≫
      (derivedPush (TopCat.ofHom (h : C(U.top, Y.top)))).mapIso bi ≪≫
        (asIso (canonicalConstantPush (TopCat.ofHom (h : C(U.top, Y.top))))).symm
  refine ⟨C, ci, fun r => ?_⟩
  let eX := localDualRestrictionStalkIso M X U i hi A B (Iso.refl _) r w
  let eY := localConstantDualRestrictionStalkIso M Y U (h : C(U.top, Y.top))
    h.isOpenEmbedding C B ci bi r w
  let eXY : sheafStalk X.top (cohomologySheaf X.top ((M.duality X).obj A).obj r) z ≅
      sheafStalk Y.top (cohomologySheaf Y.top ((M.duality Y).obj C).obj r) (h w) :=
    eX ≪≫ eY.symm
  exact eXY ≪≫ eqToIso (congrArg (fun y => sheafStalk Y.top
    (cohomologySheaf Y.top ((M.duality Y).obj C).obj r) y)
      (centeredInteriorEuclideanHomeomorph_apply n w))

end

end Submission.Obl.hs304_local_point_ball_models
