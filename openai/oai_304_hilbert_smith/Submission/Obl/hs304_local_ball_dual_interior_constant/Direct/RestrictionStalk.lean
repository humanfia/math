-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/RestrictionStalk.lean. Original source credits are retained below.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.OpenDerived
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.ConstantPullback
import Submission.Obl.hs304_regular_ball_middle_duality.Restriction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance restrictionStalkChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance restrictionStalkLocalTriangulated {X : TestSpace} (D : LocalCategoryData X) :
    D.objects.IsTriangulated := D.triangulated
local instance restrictionStalkOpenAdditive {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).Additive := openRestrictionAdditive i hi
local instance restrictionStalkOpenExact {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).PreservesHomology :=
  Submission.Lib.HS304TestTopology.openRestriction_exact ℝ (TopCat.ofHom i) hi

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- The supplied local restriction has exactly the actual cohomology stalks. -/
def localRestrictionCohomologyStalkIso (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (A : LocalCategory (L X)) (r : ℤ) (z : U.top) :
    sheafStalk U.top (cohomologySheaf U.top
      ((M.restrict X U i hi).functor.obj A).obj r) z ≅
      sheafStalk X.top (cohomologySheaf X.top A.obj r) (i z) :=
  (Submission.Lib.HS304MiddleDuality.realStalkFunctor U.top z).mapIso
    ((Submission.Obl.hs304_regular_ball_middle_duality.localRestrictionHomologyIso
      M X U i hi r).app A) ≪≫
    (Submission.Obl.hs304_regular_ball_middle_duality.openStalkIso i hi z).app
      (cohomologySheaf X.top A.obj r)

/-- An actual constant remains an actual constant under every supplied open restriction. -/
def localRestrictionRealConstantIso (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (A : LocalCategory (L X)) (ai : A.obj ≅ realConstantComplex X.top) :
    ((M.restrict X U i hi).functor.obj A).obj ≅ realConstantComplex U.top :=
  (M.restrictionUnderlying X U i hi).app A ≪≫
    (M.ambientRestriction X U i hi).functor.mapIso ai ≪≫
      (openRestrictionCanonicalIso (M.ambientRestriction X U i hi)).app
        (realConstantComplex X.top) ≪≫
      Submission.Lib.HS304DerivedSheaves.exactDerivedSingleIso
        (openSheafRestriction i hi) 0 (realConstant X.top) ≪≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf U.top) 0).mapIso
        ((hi.sheafPullbackIso (ModuleCat.{0} ℝ)).symm.app (realConstant X.top) ≪≫
          realConstantPullbackIso (TopCat.ofHom i))

/-- An arbitrary actual comparison of restricted objects transports their dual stalks. -/
def localDualRestrictionStalkIso (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (A : LocalCategory (L X)) (B : LocalCategory (L U))
    (e : (M.restrict X U i hi).functor.obj A ≅ B) (r : ℤ) (z : U.top) :
    sheafStalk X.top (cohomologySheaf X.top ((M.duality X).obj A).obj r) (i z) ≅
      sheafStalk U.top (cohomologySheaf U.top ((M.duality U).obj B).obj r) z :=
  (localRestrictionCohomologyStalkIso M X U i hi ((M.duality X).obj A) r z).symm ≪≫
    (Submission.Lib.HS304MiddleDuality.realStalkFunctor U.top z).mapIso
      ((DerivedCategory.Plus.homologyFunctor (RealSheaf U.top) r).mapIso
        ((localInclusion (L U)).mapIso
          ((M.restrict X U i hi).toDualityFunctor.compare A ≪≫
            (M.duality U).functor.mapIso e.symm.op)))

/-- Constant models can be compared on a common open chart without costalk excision. -/
def localConstantDualRestrictionStalkIso (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (A : LocalCategory (L X)) (B : LocalCategory (L U))
    (ai : A.obj ≅ realConstantComplex X.top) (bi : B.obj ≅ realConstantComplex U.top)
    (r : ℤ) (z : U.top) :
    sheafStalk X.top (cohomologySheaf X.top ((M.duality X).obj A).obj r) (i z) ≅
      sheafStalk U.top (cohomologySheaf U.top ((M.duality U).obj B).obj r) z :=
  localDualRestrictionStalkIso M X U i hi A B
    ((localInclusion (L U)).preimageIso
      (localRestrictionRealConstantIso M X U i hi A ai ≪≫ bi.symm)) r z

/-- The same restriction comparison holds for actual cohomology sheaves, before stalks. -/
def localConstantDualRestrictionSheafIso (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (A : LocalCategory (L X)) (B : LocalCategory (L U))
    (ai : A.obj ≅ realConstantComplex X.top) (bi : B.obj ≅ realConstantComplex U.top)
    (r : ℤ) :
    (openSheafRestriction i hi).obj (cohomologySheaf X.top ((M.duality X).obj A).obj r) ≅
      cohomologySheaf U.top ((M.duality U).obj B).obj r := by
  let e : (M.restrict X U i hi).functor.obj A ≅ B :=
    (localInclusion (L U)).preimageIso
      (localRestrictionRealConstantIso M X U i hi A ai ≪≫ bi.symm)
  exact ((Submission.Obl.hs304_regular_ball_middle_duality.localRestrictionHomologyIso
      M X U i hi r).app ((M.duality X).obj A)).symm ≪≫
    (DerivedCategory.Plus.homologyFunctor (RealSheaf U.top) r).mapIso
      ((localInclusion (L U)).mapIso
        ((M.restrict X U i hi).toDualityFunctor.compare A ≪≫
          (M.duality U).functor.mapIso e.symm.op))

/-- Off-degree vanishing of a dual constant is inherited by each actual open chart. -/
theorem localConstantDualRestriction_isZero (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (A : LocalCategory (L X)) (B : LocalCategory (L U))
    (ai : A.obj ≅ realConstantComplex X.top) (bi : B.obj ≅ realConstantComplex U.top)
    (r : ℤ) (hX : IsZero (cohomologySheaf X.top ((M.duality X).obj A).obj r)) :
    IsZero (cohomologySheaf U.top ((M.duality U).obj B).obj r) := by
  apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr
  intro z
  have hz := (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mp hX (i z)
  exact IsZero.of_iso hz
    (localConstantDualRestrictionStalkIso M X U i hi A B ai bi r z).symm

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct
