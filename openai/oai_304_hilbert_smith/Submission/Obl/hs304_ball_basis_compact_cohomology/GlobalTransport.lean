import Submission.Obl.hs304_ball_basis_compact_cohomology.ExactSingle
import Submission.Obl.hs304_ball_basis_compact_cohomology.Basic
import Submission.Lib.HS304DerivedSheaves.SheafComposition
import Submission.Lib.HS304TestTopology.CanonicalConstants
import Submission.Obl.hs304_verdier_core_stability.ClosedSheaves

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance transportDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance transportPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).Additive where
  map_add := by intros; rfl

/-- Exact ordinary direct image followed by actual derived direct image
agrees naturally with deriving the composite map. -/
def exactPushGlobalIso {X Y Z : TopCat.{0}} (f : X ⟶ Y) (q : Y ⟶ Z)
    [(TopCat.Sheaf.pushforward (ModuleCat ℝ) f).PreservesHomology] :
    TopCat.Sheaf.pushforward (ModuleCat ℝ) f ⋙
      DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0 ⋙ derivedPush q ≅
    DerivedCategory.Plus.singleFunctor (RealSheaf X) 0 ⋙ derivedPush (f ≫ q) :=
  Functor.isoWhiskerRight
      (exactDerivedSingleFunctorIso (TopCat.Sheaf.pushforward (ModuleCat ℝ) f) 0) (derivedPush q) ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0)
      (Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso ℝ f q).symm

theorem exactPushGlobal_isIso_iff {X Y Z : TopCat.{0}} (f : X ⟶ Y) (q : Y ⟶ Z)
    [(TopCat.Sheaf.pushforward (ModuleCat ℝ) f).PreservesHomology]
    {A B : RealSheaf X} (a : A ⟶ B) :
    IsIso ((derivedPush q).map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).map
        ((TopCat.Sheaf.pushforward (ModuleCat ℝ) f).map a))) ↔
    IsIso ((derivedPush (f ≫ q)).map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map a)) :=
  NatIso.isIso_map_iff (exactPushGlobalIso f q) a

/-- The same comparison for the one fixed target point. -/
def exactPushToPointIso {X Y : TopCat.{0}} (f : X ⟶ Y)
    [(TopCat.Sheaf.pushforward (ModuleCat ℝ) f).PreservesHomology] :
    TopCat.Sheaf.pushforward (ModuleCat ℝ) f ⋙
      DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0 ⋙ derivedPush (toPoint Y) ≅
    DerivedCategory.Plus.singleFunctor (RealSheaf X) 0 ⋙ derivedPush (toPoint X) :=
  exactPushGlobalIso f (toPoint Y)

theorem exactPushToPoint_isIso_iff {X Y : TopCat.{0}} (f : X ⟶ Y)
    [(TopCat.Sheaf.pushforward (ModuleCat ℝ) f).PreservesHomology]
    {A B : RealSheaf X} (a : A ⟶ B) :
    IsIso ((derivedPush (toPoint Y)).map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).map
        ((TopCat.Sheaf.pushforward (ModuleCat ℝ) f).map a))) ↔
    IsIso ((derivedPush (toPoint X)).map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map a)) :=
  NatIso.isIso_map_iff (exactPushToPointIso f) a

/-- The map from any chosen homeomorphic model of a subspace to its ambient space. -/
def closedModelMap {X Z : TopCat.{0}} (A : Set X) (e : Z ≃ₜ A) : Z ⟶ X :=
  TopCat.ofHom ⟨fun z => (e z).val, continuous_subtype_val.comp e.continuous⟩

/-- A closed-subspace model has exact ordinary direct image. -/
theorem closedModelMap_push_exact {X Z : TopCat.{0}} (A : Set X) (hA : IsClosed A)
    (e : Z ≃ₜ A) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) (closedModelMap A e)).PreservesHomology := by
  let e' : Z ≅ TopCat.of A := TopCat.isoOfHomeo e
  letI := Submission.Lib.HS304TestTopology.moduleSheafPushforward_exact_of_iso ℝ e'
  letI := Submission.Obl.hs304_verdier_core_stability.closedPush_exact hA
  letI := Functor.preservesFiniteColimits_of_preservesHomology
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) e'.hom)
  letI := Functor.preservesFiniteColimits_of_preservesHomology
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) (TopCat.closedIncl hA))
  change (TopCat.Sheaf.pushforward (ModuleCat ℝ) e'.hom ⋙
    TopCat.Sheaf.pushforward (ModuleCat ℝ) (TopCat.closedIncl hA)).PreservesHomology
  infer_instance

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
