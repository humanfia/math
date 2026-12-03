import Submission.Obl.hs304_sheet_projector_conjugacy.ConstantMap
import Submission.Obl.hs304_sheet_projector_conjugacy.CanonicalMultiplierLocality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

/-- Literal pullback of locally constant functions intertwines a phase with
its pullback, before any derived or native comparison. -/
theorem locallyConstantSheafPush_phase {X Y : TopCat.{0}} (f : X ⟶ Y)
    (u : LocallyConstant Y Circle) :
    (complexCoefficientMultiplier Y u).hom ≫ locallyConstantSheafPush ℂ f =
      locallyConstantSheafPush ℂ f ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f).map
          (complexCoefficientMultiplier X (u.comap f.hom)).hom := by
  apply ObjectProperty.hom_ext
  ext O s x
  rfl

theorem conjugatePushSquare {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {A A' : C} {B B' : D} (e : A ≅ A') (d : B ≅ B')
    (c : B ⟶ F.obj A) (q : B' ⟶ F.obj A') (m : A' ⟶ A') (n : B' ⟶ B')
    (hc : c ≫ F.map e.hom = d.hom ≫ q)
    (hm : n ≫ q = q ≫ F.map m) :
    (d.hom ≫ n ≫ d.inv) ≫ c = c ≫ F.map (e.hom ≫ m ≫ e.inv) := by
  have he : F.map e.inv ≫ F.map e.hom = 𝟙 _ := by
    rw [← F.map_comp, e.inv_hom_id, F.map_id]
  apply (cancel_mono (F.map e.hom)).mp
  calc
    _ = d.hom ≫ n ≫ d.inv ≫ (c ≫ F.map e.hom) := by simp only [Category.assoc]
    _ = d.hom ≫ n ≫ q := by rw [hc]; simp only [Iso.inv_hom_id_assoc]
    _ = d.hom ≫ q ≫ F.map m := by rw [hm]
    _ = c ≫ F.map e.hom ≫ F.map m := by
      rw [← Category.assoc, ← hc, Category.assoc]
    _ = _ := by simp only [F.map_comp, Category.assoc, he, Category.comp_id]

/-- The fixed canonical coefficient-one map intertwines the specified real
coefficient-plane phase with its actual source pullback. -/
theorem canonicalCoefficientMultiplier_push {X Y : TopCat.{0}} (f : X ⟶ Y)
    (u : LocallyConstant Y Circle) :
    (canonicalCoefficientMultiplier Y u).hom ≫
        constantModulePush ℝ realComplexPlaneModule f =
      constantModulePush ℝ realComplexPlaneModule f ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).map
          (canonicalCoefficientMultiplier X (u.comap f.hom)).hom := by
  let F := TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f
  let e := restrictedConstantSheafLocallyConstantIso ℂ X (algebraMap ℝ ℂ)
  let d := restrictedConstantSheafLocallyConstantIso ℂ Y (algebraMap ℝ ℂ)
  let KX := moduleSheafRestrictScalars (algebraMap ℝ ℂ) X
  let KY := moduleSheafRestrictScalars (algebraMap ℝ ℂ) Y
  let q := KY.map (locallyConstantSheafPush ℂ f)
  let m := KX.map (complexCoefficientMultiplier X (u.comap f.hom)).hom
  let n := KY.map (complexCoefficientMultiplier Y u).hom
  have hc : constantModulePush ℝ realComplexPlaneModule f ≫
      F.map e.hom = d.hom ≫ q :=
    restrictedConstantSheafLocallyConstantIso_push ℂ (algebraMap ℝ ℂ) f
  have hm : n ≫ q = q ≫ F.map m := by
    have h := congrArg KY.map (locallyConstantSheafPush_phase f u)
    simp only [Functor.map_comp] at h
    have hmap : KY.map ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f).map
        (complexCoefficientMultiplier X (u.comap f.hom)).hom) = F.map m := by
      apply ObjectProperty.hom_ext
      ext O s x
      rfl
    exact h.trans (congrArg (fun z => q ≫ z) hmap)
  exact conjugatePushSquare F e d _ q m n hc hm

end
end Submission.Obl.hs304_sheet_projector_conjugacy
