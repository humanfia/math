import Submission.Obl.hs304_ball_basis_compact_cohomology.GlobalTransport
import Submission.Obl.hs304_ball_basis_compact_cohomology.ConstantRestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CoefficientSheaf
open Submission.Obl.hs304_semialgebraic_sphere_duality

noncomputable section

local instance supportDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance supportPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).Additive where
  map_add := by intros; rfl

/-- A homeomorphic model of a closed support computes its actual derived
direct image by ordinary locally constant coefficients. -/
def supportedLocallyConstantPushIso {X M : TopCat.{0}} (A : Set X) (hA : IsClosed A)
    (e : M ≃ₜ A) :
    (derivedPush (toPoint X)).obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj (subsetCoefficientSheaf A)) ≅
      (derivedPush (toPoint M)).obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf M) 0).obj (LC M)) := by
  let p := closedModelMap A e
  let q : TopCat.of A ⟶ X := TopCat.closedIncl hA
  let ea := locallyConstantPushIsoOfHomeomorph e p q (fun _ => rfl)
  let F := DerivedCategory.Plus.singleFunctor (RealSheaf X) 0 ⋙ derivedPush (toPoint X)
  letI : (TopCat.Sheaf.pushforward (ModuleCat ℝ) p).PreservesHomology :=
    closedModelMap_push_exact A hA e
  exact (F.mapIso ea).symm ≪≫ (exactPushToPointIso p).app (LC M)

/-- The same supported calculation with the actual sheafified real constant. -/
def supportedConstantPushIso {X M : TopCat.{0}} (A : Set X) (hA : IsClosed A) (e : M ≃ₜ A) :
    (derivedPush (toPoint X)).obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj (subsetCoefficientSheaf A)) ≅
      (derivedPush (toPoint M)).obj (realConstantComplex M) :=
  supportedLocallyConstantPushIso A hA e ≪≫
    (derivedPush (toPoint M)).mapIso
      ((DerivedCategory.Plus.singleFunctor (RealSheaf M) 0).mapIso (realConstantLCIso M).symm)

/-- A commuting pair of source models transports the isomorphism property
of an actual restriction map into the ambient closed-support calculation. -/
theorem supportedRestriction_isIso_of_models {X M N : TopCat.{0}}
    (A B : Set X) (hA : IsClosed A) (hBA : B ⊆ A)
    (e : M ≃ₜ A) (d : N ≃ₜ B) (f : N ⟶ M)
    (h : ∀ z, (e (f z)).val = (d z).val)
    (hf : IsIso ((derivedPush (toPoint M)).map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf M) 0).map (lcPullbackMap f)))) :
    IsIso ((derivedPush (toPoint X)).map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map
        (subsetCoefficientRestriction A B hBA))) := by
  let p : M ⟶ X := closedModelMap A e
  let q : TopCat.of A ⟶ X := TopCat.closedIncl hA
  let j : TopCat.of B ⟶ TopCat.of A :=
    TopCat.ofHom ⟨fun b => ⟨b.val, hBA b.property⟩, by fun_prop⟩
  let F := DerivedCategory.Plus.singleFunctor (RealSheaf X) 0 ⋙ derivedPush (toPoint X)
  letI : (TopCat.Sheaf.pushforward (ModuleCat ℝ) p).PreservesHomology :=
    closedModelMap_push_exact A hA e
  have hi : IsIso (F.map (lcPushRestriction f p)) :=
    (exactPushToPoint_isIso_iff p (lcPullbackMap f)).mpr hf
  have he : ∀ z, q (e z) = p z := fun _ => rfl
  have hd : ∀ z, (j ≫ q) (d z) = (f ≫ p) z := fun z => (h z).symm
  have hh : ∀ z, e (f z) = j (d z) := fun z => Subtype.ext (h z)
  exact lcPushRestriction_isIso_of_homeomorph e d f j p q he hd hh F hi

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
