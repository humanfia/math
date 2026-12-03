-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/OpenDerived.lean. Original source credits are retained below.
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304TestTopology.OpenExtension
import Submission.Lib.HS304DerivedSheaves.DerivedAdjunction

set_option autoImplicit false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance openDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance openDerivedRestrictionAdditive {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).Additive := openRestrictionAdditive i hi

local instance openDerivedRestrictionExact {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).PreservesHomology :=
  Submission.Lib.HS304TestTopology.openRestriction_exact ℝ (TopCat.ofHom i) hi

/-- The cochain-level pinning identifies any supplied restriction with the canonical one. -/
def openRestrictionCanonicalIso {X U : TestSpace}
    {i : C(U.top, X.top)} {hi : Topology.IsOpenEmbedding i}
    (R : OpenRestriction X U i hi) :
    R.functor ≅ (openSheafRestriction i hi).rightDerivedFunctorPlus :=
  Localization.liftNatIso DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso (RealSheaf X.top))
    (DerivedCategory.Plus.Q ⋙ R.functor)
    (DerivedCategory.Plus.Q ⋙ (openSheafRestriction i hi).rightDerivedFunctorPlus)
    R.functor (openSheafRestriction i hi).rightDerivedFunctorPlus
    (R.comparison.symm ≪≫
      Submission.Lib.HS304DerivedSheaves.exactDerivedFactors (openSheafRestriction i hi))

/-- Actual derived extension by zero, computed from the accepted exact ordinary functor. -/
def derivedOpenExtension {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    Ambient U.top ⥤ Ambient X.top := by
  let F : RealSheaf U.top ⥤ RealSheaf X.top :=
    Submission.Lib.HS304TestTopology.openExtensionByZero ℝ (TopCat.ofHom i) hi
  letI : PreservesFiniteLimits F :=
    Submission.Lib.HS304TestTopology.openExtensionByZero_preservesFiniteLimits
      ℝ (TopCat.ofHom i) hi
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  exact F.rightDerivedFunctorPlus

/-- The supplied restriction has the actual derived extension by zero as left adjoint. -/
def derivedOpenExtensionRestrictionAdjunction {X U : TestSpace}
    {i : C(U.top, X.top)} {hi : Topology.IsOpenEmbedding i}
    (R : OpenRestriction X U i hi) : derivedOpenExtension i hi ⊣ R.functor := by
  let F : RealSheaf U.top ⥤ RealSheaf X.top :=
    Submission.Lib.HS304TestTopology.openExtensionByZero ℝ (TopCat.ofHom i) hi
  letI : PreservesFiniteLimits F :=
    Submission.Lib.HS304TestTopology.openExtensionByZero_preservesFiniteLimits
      ℝ (TopCat.ofHom i) hi
  let adj : F ⊣ openSheafRestriction i hi :=
    Submission.Lib.HS304TestTopology.openExtensionRestrictionAdjunction
      ℝ (TopCat.ofHom i) hi
  letI := adj.isLeftAdjoint
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  letI : (Submission.Lib.HS304TestTopology.openExtensionByZero
      ℝ (TopCat.ofHom i) hi).Additive := ‹F.Additive›
  exact (Submission.Lib.HS304DerivedSheaves.exactDerivedAdjunction
    (F := F) (G := openSheafRestriction i hi) adj).ofNatIsoRight
    (openRestrictionCanonicalIso R).symm

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct
