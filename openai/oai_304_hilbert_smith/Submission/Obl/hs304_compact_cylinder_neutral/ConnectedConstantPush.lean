import Submission.Obl.hs304_compact_cylinder_neutral.PushToPointZero
import Submission.Lib.HS304CompactSourceFunctors.CanonicalConstants
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304TestTopology
open Submission.Lib.HS304SheafCharacters
open Submission.Obl.hs304_open_core_image_duality.AmbientSupport

noncomputable section

local instance connectedPushPointSubsingleton : Subsingleton TestSpace.point.top := by
  change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance

/-- The ordinary coefficient-one constant map to the actual one-point
space is invertible on every nonempty preconnected source. -/
theorem constantPushMap_isIso_of_preconnected {X : TopCat.{0}} [PreconnectedSpace X]
    [Nonempty X] (q : X ⟶ TestSpace.point.top) : IsIso (constantPushMap q) := by
  let P := TestSpace.point.top
  let eX : realConstant X ≅ locallyConstantModuleSheaf ℝ X :=
    constantSheafLocallyConstantIso ℝ X
  let g : realConstant P ⟶ (TopCat.Sheaf.pushforward (ModuleCat ℝ) q).obj
      (locallyConstantModuleSheaf ℝ X) :=
    constantPushMap q ≫ (TopCat.Sheaf.pushforward (ModuleCat ℝ) q).map eX.hom
  let τ := Functor.whiskerLeft (Opens.map q).op (constantToLocallyConstant ℝ X)
  have hu : realConstantUnit X ≫ eX.hom.hom = constantToLocallyConstant ℝ X :=
    toSheafify_sheafifyLift _ _ _
  have hcomp : realConstantUnit P ≫ g.hom = τ := by
    change realConstantUnit P ≫ ((constantPushMap q).hom ≫ _) = τ
    rw [← Category.assoc]
    rw [show realConstantUnit P ≫ (constantPushMap q).hom =
      Functor.whiskerLeft (Opens.map q).op (realConstantUnit X) from
        constantModulePush_unit ℝ (ModuleCat.of ℝ ℝ) q]
    apply NatTrans.ext
    funext U
    exact congr_app hu ((Opens.map q).op.obj U)
  have htop : IsIso (τ.app (op ⊤)) := by
    let W : Opens X := (Opens.map q).obj ⊤
    have hW : W = ⊤ := by ext x; rfl
    letI : PreconnectedSpace W := by
      rw [hW]
      exact Subtype.preconnectedSpace isPreconnected_univ
    let z : W := ⟨Classical.choice (inferInstance : Nonempty X), trivial⟩
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (fun a : ℝ => LocallyConstant.const W a)
    constructor
    · intro a b hab
      exact congrArg (fun f : LocallyConstant W ℝ => f z) hab
    · intro f
      refine ⟨f z, ?_⟩
      apply LocallyConstant.ext
      intro y
      exact f.apply_eq_of_preconnectedSpace z y
  have hstalk : ∀ z : P, IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) z).map g.hom) := by
    intro z
    let S := TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) z
    haveI : IsIso (S.map τ) := by
      let A : TopCat.Presheaf (ModuleCat ℝ) P :=
        (Functor.const (Opens P)ᵒᵖ).obj (ModuleCat.of ℝ ℝ)
      let B : TopCat.Presheaf (ModuleCat ℝ) P := ((TopCat.Sheaf.pushforward (ModuleCat ℝ) q).obj
        (locallyConstantModuleSheaf ℝ X)).obj
      haveI : IsIso (A.germ ⊤ z trivial) :=
        (subsingletonGlobalSectionsStalkIso A z).isIso_hom
      haveI : IsIso (B.germ ⊤ z trivial) :=
        (subsingletonGlobalSectionsStalkIso B z).isIso_hom
      haveI : IsIso (τ.app (op ⊤)) := htop
      apply (isIso_comp_left_iff (A.germ ⊤ z trivial) (S.map τ)).mp
      rw [TopCat.Presheaf.stalkFunctor_map_germ]
      change IsIso (τ.app (op ⊤) ≫ B.germ ⊤ z trivial)
      infer_instance
    haveI : IsIso (S.map (realConstantUnit P)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso z (ModuleCat ℝ)
        ((Functor.const (Opens P)ᵒᵖ).obj (ModuleCat.of ℝ ℝ))
    apply (isIso_comp_left_iff (S.map (realConstantUnit P)) (S.map g.hom)).mp
    rw [← S.map_comp, hcomp]
    infer_instance
  haveI hg : IsIso g := by
    letI := hstalk
    exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso g
  exact (isIso_comp_right_iff (constantPushMap q)
    ((TopCat.Sheaf.pushforward (ModuleCat ℝ) q).map eX.hom)).mp hg

end
end Submission.Obl.hs304_compact_cylinder_neutral
