import Submission.Lib.HS304TestTopology.DerivedOpenBaseChange
import Submission.Lib.HS304DerivedSheaves.SheafComposition
import Submission.Lib.HS304SheafWitt.Basic

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Functor TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance composedOpenDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance composedOpenRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive := ⟨by intros; rfl⟩
local instance composedOpenSourceAdditive {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    (sourcePreimageRestriction ℝ q U).Additive := ⟨by intros; rfl⟩

/-- Compose direct images in the order used by the pinned orbit/collapse map. -/
def threePushIso {X₀ X₁ X₂ X₃ : TopCat.{0}}
    (c : X₀ ⟶ X₁) (q : X₁ ⟶ X₂) (t : X₂ ⟶ X₃) :
    derivedPush (c ≫ q ≫ t) ≅ derivedPush c ⋙ derivedPush q ⋙ derivedPush t :=
  derivedPushforwardCompIso ℝ c (q ≫ t) ≪≫
    isoWhiskerLeft (derivedPush c) (derivedPushforwardCompIso ℝ q t)

/-- A natural open comparison assembled in that same order. It is defined
on every source object, so comparison defects remain natural transformations. -/
def composedOpenPushIso {X₀ X₁ X₂ X₃ : TopCat.{0}}
    (c : X₀ ⟶ X₁) (q : X₁ ⟶ X₂) (t : X₂ ⟶ X₃) (U : Opens X₃) :
    derivedPush (c ≫ q ≫ t) ⋙ (topologicalRestriction ℝ U).rightDerivedFunctorPlus ≅
      (sourcePreimageRestriction ℝ (c ≫ q ≫ t) U).rightDerivedFunctorPlus ⋙
        derivedPush (restrictedProjection (c ≫ q ≫ t) U) := by
  let U₂ := (Opens.map t).obj U
  let U₁ := (Opens.map q).obj U₂
  let U₀ := (Opens.map c).obj U₁
  let c' := restrictedProjection c U₁
  let q' := restrictedProjection q U₂
  let t' := restrictedProjection t U
  let R₃ := (topologicalRestriction ℝ U).rightDerivedFunctorPlus
  let R₀ := (topologicalRestriction ℝ U₀).rightDerivedFunctorPlus
  let e₀ := isoWhiskerRight (threePushIso c q t) R₃
  let e₁ := isoWhiskerLeft (derivedPush c ⋙ derivedPush q)
    (derivedPushforwardOpenRestrictionIso ℝ t U)
  let e₂ := isoWhiskerRight (isoWhiskerLeft (derivedPush c)
    (derivedPushforwardOpenRestrictionIso ℝ q U₂)) (derivedPush t')
  let e₃ := isoWhiskerRight (derivedPushforwardOpenRestrictionIso ℝ c U₁)
    (derivedPush q' ⋙ derivedPush t')
  let e₄ := isoWhiskerLeft R₀ (threePushIso c' q' t').symm
  exact e₀ ≪≫ e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄

/-- The original two-unit comparison cancels against exactly this threefold
composition isomorphism; no separate associativity normalization is needed. -/
theorem threePushIso_comparison {X₀ X₁ X₂ X₃ : TopCat.{0}}
    (c : X₀ ⟶ X₁) (q : X₁ ⟶ X₂) (t : X₂ ⟶ X₃)
    (P : Ambient X₂) (A : Ambient X₁) (B : Ambient X₀)
    (u : P ⟶ (derivedPush q).obj A) (v : A ⟶ (derivedPush c).obj B) :
    ((derivedPush t).map u ≫
        (derivedPushforwardCompIso ℝ q t).inv.app A ≫
        (derivedPush (q ≫ t)).map v ≫
        (derivedPushforwardCompIso ℝ c (q ≫ t)).inv.app B) ≫
        (threePushIso c q t).hom.app B =
      (derivedPush t).map (u ≫ (derivedPush q).map v) := by
  simp only [threePushIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  erw [(derivedPushforwardCompIso ℝ q t).hom.naturality v]
  simp only [Functor.comp_map, Iso.inv_hom_id_app_assoc]
  change (derivedPush t).map u ≫ (derivedPush t).map ((derivedPush q).map v) = _
  exact ((derivedPush t).map_comp u ((derivedPush q).map v)).symm

end
end Submission.Obl.hs304_sheet_projector_conjugacy
