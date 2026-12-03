-- Adapted from this LOT tree, obligation o202, session x0838, commit 30efcdd305b0, Submission/Obl/hs304_closed_ball_costalk_vanishing/PointSections.lean.
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.ExtComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_point_ball_models.NumericalBall

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_ball_dual_constant_envelope

noncomputable section

/-- The distinguished point of the fixed point space. -/
def pointZero : TestSpace.point.top := ⟨0, rfl⟩

local instance pointSectionsPointSubsingleton : Subsingleton TestSpace.point.top := by
  change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance

/-- The complement of a closed point, as an actual open subset. -/
def puncturedOpen (X : TopCat.{0}) [T1Space X] (z : X) : Opens X :=
  ⟨{z}ᶜ, isOpen_compl_singleton⟩

/-- Actual global sections that vanish on the complement of the point. -/
def SupportedSection (X : TopCat.{0}) [T1Space X] (z : X) (F : RealSheaf X) :=
  {s : F.obj.obj (op ⊤) //
    F.obj.map (homOfLE (le_top : puncturedOpen X z ≤ ⊤)).op s = 0}

/-- Such a section vanishes on every open subset not containing the point. -/
theorem supportedSection_res_eq_zero {X : TopCat.{0}} [T1Space X] {z : X}
    {F : RealSheaf X} (s : SupportedSection X z F) (U : Opens X) (hz : z ∉ U) :
    F.obj.map (homOfLE (le_top : U ≤ ⊤)).op s.val = 0 := by
  have hU : U ≤ puncturedOpen X z := by
    intro x hx hxy
    exact hz (hxy ▸ hx)
  rw [← res_res F (le_top : puncturedOpen X z ≤ ⊤) hU s.val, s.property, map_zero]

/-- The locally constant coefficient model of the actual point direct image. -/
def pointLC (X : TopCat.{0}) (z : X) : RealSheaf X :=
  (TopCat.Sheaf.pushforward (ModuleCat ℝ)
    (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
      (Submission.Lib.HS304SheafCharacters.locallyConstantModuleSheaf ℝ TestSpace.point.top)

/-- The fixed constant point sheaf is canonically the locally constant model. -/
def pointSheafLCIso (X : TopCat.{0}) (z : X) : pointSheaf X z ≅ pointLC X z :=
  (TopCat.Sheaf.pushforward (ModuleCat ℝ)
    (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).mapIso
      (Submission.Lib.HS304SheafCharacters.constantSheafLocallyConstantIso ℝ TestSpace.point.top)

abbrev pointLCSection {X : TopCat.{0}} (z : X) (U : Opens X) :=
  LocallyConstant {x : TestSpace.point.top | z ∈ U} ℝ

/-- The global coefficient one of the point direct image. -/
def pointLCOne (X : TopCat.{0}) (z : X) : (pointLC X z).obj.obj (op ⊤) :=
  LocallyConstant.const _ 1

/-- A morphism out of the point direct image yields a section supported at that point. -/
def pointLCToSupportedSection {X : TopCat.{0}} [T1Space X] {z : X} {F : RealSheaf X}
    (f : pointLC X z ⟶ F) : SupportedSection X z F := by
  refine ⟨(f.hom.app (op ⊤)) (pointLCOne X z), ?_⟩
  let i := (homOfLE (le_top : puncturedOpen X z ≤ ⊤)).op
  have h0 : (pointLC X z).obj.map i (pointLCOne X z) = 0 := by
    apply LocallyConstant.ext
    intro x
    exact (x.property rfl).elim
  have h := congrArg (fun g => g (pointLCOne X z)) (f.hom.naturality i)
  change (f.hom.app (op (puncturedOpen X z))) ((pointLC X z).obj.map i (pointLCOne X z)) =
    F.obj.map i ((f.hom.app (op ⊤)) (pointLCOne X z)) at h
  rw [h0, map_zero] at h
  exact h.symm

/-- The sectionwise map prescribed by a supported global section. -/
def supportedSectionToPointLCApp {X : TopCat.{0}} [T1Space X] {z : X}
    {F : RealSheaf X} (s : SupportedSection X z F) (U : Opens X) :
    (pointLC X z).obj.obj (op U) ⟶ F.obj.obj (op U) := by
  classical
  exact if hz : z ∈ U then ModuleCat.ofHom
    { toFun := fun a : pointLCSection z U =>
        a ⟨pointZero, hz⟩ • F.obj.map (homOfLE (le_top : U ≤ ⊤)).op s.val
      map_add' := by intro a b; exact add_smul _ _ _
      map_smul' := by intro r a; exact mul_smul _ _ _ }
    else 0

lemma supportedSectionToPointLCApp_of_mem {X : TopCat.{0}} [T1Space X] {z : X}
    {F : RealSheaf X} (s : SupportedSection X z F) (U : Opens X) (hz : z ∈ U)
    (a : pointLCSection z U) :
    supportedSectionToPointLCApp s U a =
      a ⟨pointZero, hz⟩ • F.obj.map (homOfLE (le_top : U ≤ ⊤)).op s.val := by
  simp [supportedSectionToPointLCApp, hz]

lemma supportedSectionToPointLCApp_of_not_mem {X : TopCat.{0}} [T1Space X] {z : X}
    {F : RealSheaf X} (s : SupportedSection X z F) (U : Opens X) (hz : z ∉ U)
    (a : pointLCSection z U) : supportedSectionToPointLCApp s U a = 0 := by
  simp [supportedSectionToPointLCApp, hz]

/-- A supported section defines an actual sheaf morphism from the point direct image. -/
def supportedSectionToPointLC {X : TopCat.{0}} [T1Space X] {z : X} {F : RealSheaf X}
    (s : SupportedSection X z F) : pointLC X z ⟶ F where
  hom := {
    app U := supportedSectionToPointLCApp s U.unop
    naturality := by
      intro U V i
      ext a
      have hVU : V.unop ≤ U.unop := i.unop.le
      have hi : i = (homOfLE hVU).op := Subsingleton.elim _ _
      subst i
      by_cases hzV : z ∈ V.unop
      · have hzU : z ∈ U.unop := hVU hzV
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
          supportedSectionToPointLCApp_of_mem s V.unop hzV,
          supportedSectionToPointLCApp_of_mem s U.unop hzU, map_smul]
        rw [res_res F (le_top : U.unop ≤ ⊤) hVU s.val]
        rfl
      · rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
          supportedSectionToPointLCApp_of_not_mem s V.unop hzV]
        by_cases hzU : z ∈ U.unop
        · rw [supportedSectionToPointLCApp_of_mem s U.unop hzU, map_smul,
            res_res F (le_top : U.unop ≤ ⊤) hVU s.val,
            supportedSection_res_eq_zero s V.unop hzV, smul_zero]
        · rw [supportedSectionToPointLCApp_of_not_mem s U.unop hzU, map_zero] }

lemma pointLCToSupportedSection_supportedSectionToPointLC {X : TopCat.{0}}
    [T1Space X] {z : X} {F : RealSheaf X} (s : SupportedSection X z F) :
    pointLCToSupportedSection (supportedSectionToPointLC s) = s := by
  apply Subtype.ext
  change supportedSectionToPointLCApp s ⊤ (pointLCOne X z) = s.val
  rw [supportedSectionToPointLCApp_of_mem s ⊤ (show z ∈ (⊤ : Opens X) from trivial)]
  change (1 : ℝ) • F.obj.map (homOfLE (le_top : (⊤ : Opens X) ≤ ⊤)).op s.val = s.val
  rw [one_smul]
  change F.obj.map (𝟙 _) s.val = s.val
  rw [F.obj.map_id]
  rfl

lemma supportedSectionToPointLC_pointLCToSupportedSection {X : TopCat.{0}}
    [T1Space X] {z : X} {F : RealSheaf X} (f : pointLC X z ⟶ F) :
    supportedSectionToPointLC (pointLCToSupportedSection f) = f := by
  apply ObjectProperty.hom_ext
  ext U a
  change pointLCSection z U.unop at a
  change supportedSectionToPointLCApp (pointLCToSupportedSection f) U.unop a = f.hom.app U a
  by_cases hz : z ∈ U.unop
  · rw [supportedSectionToPointLCApp_of_mem _ U.unop hz]
    have ha : (a : pointLCSection z U.unop) = a ⟨pointZero, hz⟩ •
        (pointLC X z).obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op (pointLCOne X z) := by
      apply LocallyConstant.ext
      intro x
      change a x = a ⟨pointZero, hz⟩ * 1
      rw [mul_one]
      apply congrArg a
      apply Subtype.ext
      exact Subsingleton.elim _ _
    have hnat := congrArg (fun g => g (pointLCOne X z))
      (f.hom.naturality (homOfLE (le_top : U.unop ≤ ⊤)).op)
    change f.hom.app U ((pointLC X z).obj.map
        (homOfLE (le_top : U.unop ≤ ⊤)).op (pointLCOne X z)) =
      F.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op
        ((pointLCToSupportedSection f).val) at hnat
    rw [← hnat, ← map_smul, ← ha]
  · rw [supportedSectionToPointLCApp_of_not_mem _ U.unop hz]
    have ha : a = 0 := by
      apply LocallyConstant.ext
      intro x
      exact (hz x.property).elim
    rw [ha, map_zero]

/-- The coefficient-one point direct image represents global sections supported at the point. -/
def pointLCSectionEquiv (X : TopCat.{0}) [T1Space X] (z : X) (F : RealSheaf X) :
    (pointLC X z ⟶ F) ≃ SupportedSection X z F where
  toFun := pointLCToSupportedSection
  invFun := supportedSectionToPointLC
  left_inv := supportedSectionToPointLC_pointLCToSupportedSection
  right_inv := pointLCToSupportedSection_supportedSectionToPointLC

/-- The ordinary point sheaf in the frozen theorem represents supported global sections. -/
def pointHomSupportedSectionEquiv (X : TopCat.{0}) [T1Space X] (z : X) (F : RealSheaf X) :
    (pointSheaf X z ⟶ F) ≃ SupportedSection X z F :=
  (pointSheafLCIso X z).homFromEquiv.trans (pointLCSectionEquiv X z F)

/-- The supported section description respects morphisms of the target sheaf. -/
theorem pointHomSupportedSectionEquiv_comp_val {X : TopCat.{0}} [T1Space X] {z : X}
    {F G : RealSheaf X} (f : pointSheaf X z ⟶ F) (g : F ⟶ G) :
    ((pointHomSupportedSectionEquiv X z G) (f ≫ g)).val =
      g.hom.app (op ⊤) (((pointHomSupportedSectionEquiv X z F) f).val) := rfl

end
end Submission.Obl.hs304_local_point_ball_models.NumericalBall
