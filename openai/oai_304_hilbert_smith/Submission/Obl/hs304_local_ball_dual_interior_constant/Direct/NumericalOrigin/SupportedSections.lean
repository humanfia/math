-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/SupportedSections.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/SupportedSections.lean.
import Submission.Lib.HS304SheafWitt.Basic
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.CategoryTheory.Linear.Yoneda

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open scoped Classical

noncomputable section

local instance (X : TopCat.{0}) : Linear ℝ (RealSheaf X) := realSheafLinear X

variable {X : TopCat.{0}}

/-- Global sections whose restriction is zero on every open missing the specified point. -/
def pointSupportedSections (z : X) (F : RealSheaf X) :
    Submodule ℝ (F.obj.obj (op ⊤)) where
  carrier := {s | ∀ (U : Opens X), z ∉ U →
    F.obj.map (homOfLE (le_top : U ≤ ⊤)).op s = 0}
  zero_mem' := by simp
  add_mem' := by intro s t hs ht U hz; simp [hs U hz, ht U hz]
  smul_mem' := by intro c s hs U hz; simp [hs U hz]

/-- The supported-section condition can be checked on the complement of a closed point. -/
lemma mem_pointSupportedSections_iff {z : X} (hz : IsClosed ({z} : Set X))
    (F : RealSheaf X) (s : F.obj.obj (op ⊤)) :
    s ∈ pointSupportedSections z F ↔
      F.obj.map (homOfLE (le_top : (⟨{z}ᶜ, hz.isOpen_compl⟩ : Opens X) ≤ ⊤)).op s = 0 := by
  constructor
  · intro hs
    exact hs _ (by simp)
  · intro hs U hU
    have h : U ≤ (⟨{z}ᶜ, hz.isOpen_compl⟩ : Opens X) := by
      intro x hx
      change x ≠ z
      intro e
      exact hU (e ▸ hx)
    calc
      _ = F.obj.map (homOfLE h).op
          (F.obj.map (homOfLE (le_top : (⟨{z}ᶜ, hz.isOpen_compl⟩ : Opens X) ≤ ⊤)).op s) := by
            rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
            rfl
      _ = 0 := by rw [hs, map_zero]

private def skyscraperValueIso (z : X) (U : Opens X) (hz : z ∈ U) :
    ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)).obj.obj (op U) ≅
      ModuleCat.of ℝ ℝ :=
  eqToIso (ite_eq_left hz)

private lemma skyscraperValueIso_naturality (z : X) {U V : Opens X}
    (i : V ⟶ U) (hz : z ∈ V) :
    (skyscraperValueIso z U (i.le hz)).inv ≫
      ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)).obj.map i.op ≫
      (skyscraperValueIso z V hz).hom = 𝟙 _ := by
  simp [skyscraperValueIso, skyscraperSheafFunctor, skyscraperSheaf,
    skyscraperPresheaf, hz, i.le hz]

/-- A supported section determines a morphism from the one-dimensional skyscraper. -/
def supportedSectionToSkyscraperHom (z : X) (F : RealSheaf X)
    (s : pointSupportedSections z F) :
    (skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ) ⟶ F :=
  ObjectProperty.homMk {
    app := fun U => if hz : z ∈ U.unop then
      (skyscraperValueIso z U.unop hz).hom ≫
        ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ _
          (F.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op s.val))
      else 0
    naturality := by
      intro U V i
      by_cases hz : z ∈ V.unop
      · have hu : z ∈ U.unop := i.unop.le hz
        simp only [dite_eq_left hz, dite_eq_left hu]
        apply (cancel_epi (skyscraperValueIso z U.unop hu).inv).mp
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        have hn := skyscraperValueIso_naturality z i.unop hz
        have hm :
            (skyscraperValueIso z U.unop hu).inv ≫
              ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)).obj.map i =
              (skyscraperValueIso z V.unop hz).inv := by
          apply (cancel_mono (skyscraperValueIso z V.unop hz).hom).mp
          simpa using hn
        rw [← Category.assoc, hm, Iso.inv_hom_id_assoc]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro c
        change c • F.obj.map (homOfLE (le_top : V.unop ≤ ⊤)).op s.val =
          F.obj.map i (c • F.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op s.val)
        rw [map_smul]
        congr 1
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl
      · simp only [dite_eq_right hz, comp_zero]
        by_cases hu : z ∈ U.unop
        · simp only [dite_eq_left hu]
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro c
          change 0 = F.obj.map i
            (((skyscraperValueIso z U.unop hu).hom c) •
              F.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op s.val)
          rw [map_smul]
          have hs := s.property V.unop hz
          have hh : F.obj.map i (F.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op s.val) = 0 := by
            rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
            exact hs
          rw [hh, smul_zero]
        · simp [dite_eq_right hu] }

/-- Evaluate a skyscraper morphism at the global section `1`. -/
def skyscraperHomToSupportedSection (z : X) (F : RealSheaf X)
    (f : (skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ) ⟶ F) :
    pointSupportedSections z F := by
  let a := (skyscraperValueIso z ⊤ (by trivial)).inv (1 : ℝ)
  refine ⟨f.hom.app (op ⊤) a, ?_⟩
  intro U hz
  have hn := ConcreteCategory.congr_hom (f.hom.naturality
    (homOfLE (le_top : U ≤ ⊤)).op) a
  have hzero : ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)).obj.map
      (homOfLE (le_top : U ≤ ⊤)).op a = 0 := by
    let : Subsingleton (((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)).obj.obj (op U)) :=
      ModuleCat.subsingleton_of_isZero ((isZero_zero (ModuleCat ℝ)).of_iso
        ((isTerminalSkyscraperSheafObjObjOfNotMem (p₀ := z)
          (A := ModuleCat.of ℝ ℝ) hz).uniqueUpToIso (isZero_zero _).isTerminal))
    exact Subsingleton.elim _ _
  simpa only [ConcreteCategory.comp_apply, hzero, map_zero] using hn.symm

/-- Ordinary Hom from the real skyscraper is precisely the module of supported sections. -/
def skyscraperHomSupportedEquiv (z : X) (F : RealSheaf X) :
    ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ) ⟶ F) ≃ₗ[ℝ]
      pointSupportedSections z F where
  toFun := skyscraperHomToSupportedSection z F
  invFun := supportedSectionToSkyscraperHom z F
  left_inv f := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    by_cases hz : z ∈ U.unop
    · apply (cancel_epi (skyscraperValueIso z U.unop hz).inv).mp
      dsimp only [supportedSectionToSkyscraperHom, skyscraperHomToSupportedSection, ObjectProperty.homMk]
      simp only [dite_eq_left hz, Iso.inv_hom_id_assoc]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      have hn := ConcreteCategory.congr_hom (f.hom.naturality
        (homOfLE (le_top : U.unop ≤ ⊤)).op)
        ((skyscraperValueIso z ⊤ (by trivial)).inv c)
      have hm := ConcreteCategory.congr_hom
        (skyscraperValueIso_naturality z
          (homOfLE (le_top : U.unop ≤ ⊤)) hz) c
      simp only [ModuleCat.comp_apply] at hm hn ⊢
      have hh : ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)).obj.map
          (homOfLE (le_top : U.unop ≤ ⊤)).op
          ((skyscraperValueIso z ⊤ (by trivial)).inv c) =
            (skyscraperValueIso z U.unop hz).inv c := by
        apply (ModuleCat.mono_iff_injective (skyscraperValueIso z U.unop hz).hom).mp
          inferInstance
        simpa using hm
      rw [hh] at hn
      change c • F.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op
          (f.hom.app (op ⊤) ((skyscraperValueIso z ⊤ (by trivial)).inv 1)) =
        f.hom.app U ((skyscraperValueIso z U.unop hz).inv c)
      rw [hn, ← map_smul, ← map_smul, ← map_smul]
      simp
    · have : Subsingleton (((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)).obj.obj U) :=
        ModuleCat.subsingleton_of_isZero ((isZero_zero (ModuleCat ℝ)).of_iso
          ((isTerminalSkyscraperSheafObjObjOfNotMem (p₀ := z)
            (A := ModuleCat.of ℝ ℝ) hz).uniqueUpToIso (isZero_zero _).isTerminal))
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      have : c = 0 := Subsingleton.elim _ _
      simp [this]
  right_inv s := by
    apply Subtype.ext
    dsimp only [skyscraperHomToSupportedSection, supportedSectionToSkyscraperHom, ObjectProperty.homMk]
    simp only [dite_eq_left (show z ∈ (⊤ : Opens X) by trivial)]
    change (LinearMap.toSpanSingleton ℝ _
        (F.obj.map (homOfLE (le_top : (⊤ : Opens X) ≤ ⊤)).op s.val))
          ((skyscraperValueIso z ⊤ (by trivial)).hom
            ((skyscraperValueIso z ⊤ (by trivial)).inv 1)) = s.val
    have hh : (skyscraperValueIso z ⊤ (by trivial)).hom
        ((skyscraperValueIso z ⊤ (by trivial)).inv 1) = 1 := by
      rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]
      rfl
    rw [hh]
    simp
  map_add' f g := by
    apply Subtype.ext
    rfl
  map_smul' c f := by
    apply Subtype.ext
    rfl

/-- Supported sections form a real-linear functor of the coefficient sheaf. -/
def pointSupportFunctor (z : X) : RealSheaf X ⥤ ModuleCat.{0} ℝ where
  obj F := ModuleCat.of ℝ (pointSupportedSections z F)
  map {F G} f := ModuleCat.ofHom {
    toFun := fun s => ⟨f.hom.app (op ⊤) s.val, by
      intro U hU
      have hn := ConcreteCategory.congr_hom
        (f.hom.naturality (homOfLE (le_top : U ≤ ⊤)).op) s.val
      simpa only [ConcreteCategory.comp_apply, s.property U hU, map_zero] using hn.symm⟩
    map_add' := by intro s t; apply Subtype.ext; exact map_add _ _ _
    map_smul' := by intro c s; apply Subtype.ext; exact map_smul _ _ _ }

scoped instance pointSupportFunctorAdditive (z : X) : (pointSupportFunctor z).Additive where
  map_add := by intros; rfl

/-- The supported-section identification is natural in the sheaf. -/
def pointSupportCoyonedaIso (z : X) :
    (linearCoyoneda ℝ (RealSheaf X)).obj
      (op ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ))) ≅ pointSupportFunctor z :=
  NatIso.ofComponents (fun F => (skyscraperHomSupportedEquiv z F).toModuleIso)
    (by intro F G f; rfl)

end
end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin
