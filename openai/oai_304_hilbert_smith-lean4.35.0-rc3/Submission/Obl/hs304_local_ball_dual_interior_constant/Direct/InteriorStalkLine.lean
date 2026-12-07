-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/InteriorStalkLine.lean. Original source credits are retained below.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.RestrictionStalk
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.InteriorCharts
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.StalkCostalkLinear

set_option autoImplicit false
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance interiorStalkChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance interiorStalkAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X
local instance interiorStalkLocalTriangulated {X : TestSpace} (D : LocalCategoryData X) :
    D.objects.IsTriangulated := D.triangulated

/-- The numerical full-Euclidean origin costalk gives every actual interior dual stalk.
The proof uses the local theory's open restrictions and a homeomorphism sending the
chosen point to the origin; no separate costalk excision theorem is required. -/
def ballInteriorDualStalkLine {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L)
    (x : TestCategory TestSpace.point.top)
    (xi : x.obj ≅ realConstantComplex TestSpace.point.top)
    (xd : (M.duality TestSpace.point).obj ((coreToLocal (L TestSpace.point)).obj x) ≅
      ((coreToLocal (L TestSpace.point)).obj x)⟦-(2 * j + 3 : ℤ)⟧)
    (n : ℕ) (A : LocalCategory (L (TestSpace.closedBall n)))
    (ai : A.obj ≅ realConstantComplex (TestSpace.closedBall n).top)
    (z : (TestSpace.closedBall n).top) (hz : z.val ∈ Metric.ball 0 1)
    (hn : ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top
      (⟨0, trivial⟩ : (TestSpace.euclideanOpen n ⊤).top)))).obj
        (realConstantComplex TestSpace.point.top) ⟶
          (realConstantComplex (TestSpace.euclideanOpen n ⊤).top)⟦(n : ℤ)⟧) ≃ₗ[ℝ] ℝ) :
    sheafStalk (TestSpace.closedBall n).top
      (cohomologySheaf (TestSpace.closedBall n).top ((M.duality (TestSpace.closedBall n)).obj A).obj
        ((2 * j + 3 : ℤ) - n)) z ≃ₗ[ℝ] ℝ := by
  let X := TestSpace.closedBall n
  let U := ballInteriorEuclideanTest n
  let Y := TestSpace.euclideanOpen n ⊤
  let d : ℤ := 2 * j + 3
  let q : ℤ := d - n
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
  let eX := localDualRestrictionStalkIso M X U i hi A B (Iso.refl _) q w
  let eY := localConstantDualRestrictionStalkIso M Y U (h : C(U.top, Y.top))
    h.isOpenEmbedding C B ci bi q w
  let eXY : sheafStalk X.top (cohomologySheaf X.top ((M.duality X).obj A).obj q) z ≅
      sheafStalk Y.top (cohomologySheaf Y.top ((M.duality Y).obj C).obj q) (h w) :=
    eX ≪≫ eY.symm
  let z₀ : Y.top := ⟨0, trivial⟩
  have h₀ : h w = z₀ := centeredInteriorEuclideanHomeomorph_apply n w
  let e₀ : sheafStalk Y.top (cohomologySheaf Y.top ((M.duality Y).obj C).obj q) (h w) ≅
      sheafStalk Y.top (cohomologySheaf Y.top ((M.duality Y).obj C).obj q) z₀ :=
    eqToIso (congrArg (fun y => sheafStalk Y.top
      (cohomologySheaf Y.top ((M.duality Y).obj C).obj q) y) h₀)
  let eT : C.obj⟦d - q⟧ ≅ (realConstantComplex Y.top)⟦(n : ℤ)⟧ :=
    (shiftFunctor _ (d - q)).mapIso ci ≪≫
      eqToIso (congrArg (fun t : ℤ => (realConstantComplex Y.top)⟦t⟧)
        (by dsimp [d, q]; omega))
  let line := localDualStalkLineIsoOfCostalkLine M x xi xd Y C q z₀
    ((Linear.homCongr ℝ (Iso.refl _) eT).trans hn)
  exact (eXY ≪≫ e₀).toLinearEquiv.trans line

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct
