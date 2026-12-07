-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/OpenConstant.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_verdier_core_stability.VanishingSheaf
import Submission.Obl.hs304_verdier_sphere_line.ConstantSheaf
import Submission.Obl.hs304_semialgebraic_sphere_duality.OpenExtensionRecognition
import Submission.Lib.HS304TestTopology.OpenRestriction

/-! Actual open constant sheaves as the accepted relative vanishing sheaf. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_verdier_core_stability

noncomputable section

variable {X : TopCat.{0}}

/-- A locally constant section vanishing at a point vanishes on a neighborhood,
so the accepted vanishing sheaf has zero stalks on its vanishing set. -/
theorem vanishingSheaf_stalk_isZero (Z : Set X) (x : X) (hxZ : x ∈ Z) :
    IsZero (sheafStalk X (vanishingSheaf Z) x) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  apply _root_.subsingleton_of_forall_eq 0
  intro a
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (vanishingSheaf Z).obj a
  let f : LocallyConstant V ℝ := s.val
  have hfx : f ⟨x, hxV⟩ = 0 := s.property ⟨x, hxV⟩ hxZ
  let W : Opens X := ⟨(Subtype.val : V → X) '' (f ⁻¹' {0}),
    V.isOpen.isOpenMap_subtype_val _ (f.isLocallyConstant.isOpen_fiber 0)⟩
  have hxW : x ∈ W := ⟨⟨x, hxV⟩, hfx, rfl⟩
  have hWV : W ≤ V := by rintro y ⟨v, hv, rfl⟩; exact v.property
  have hs0 : (vanishingSheaf Z).obj.map (homOfLE hWV).op s = 0 := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro w
    obtain ⟨v, hv, hvw⟩ := w.property
    change f ⟨w.val, hWV w.property⟩ = 0
    have he : v = (⟨w.val, hWV w.property⟩ : V) := Subtype.ext hvw
    rw [← he]
    exact hv
  rw [← TopCat.Presheaf.germ_res_apply (vanishingSheaf Z).obj (homOfLE hWV) x hxW s,
    hs0, map_zero]

/-- On an open subset disjoint from the vanishing set, the inclusion of
vanishing functions is an isomorphism on every section module. -/
theorem vanishingInclusion_app_isIso {Z : Set X} (V : Opens X)
    (hVZ : Disjoint (V : Set X) Z) :
    IsIso ((vanishingInclusion Z).hom.app (op V)) := by
  let e : vanishingSubmodule Z V ≃ₗ[ℝ] LocallyConstant V ℝ := {
    toFun := Subtype.val
    invFun f := ⟨f, fun x hxZ => (Set.disjoint_left.mp hVZ x.property hxZ).elim⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  exact (inferInstance : IsIso e.toModuleIso.hom)

/-- The actual restriction of the relative vanishing sheaf is the actual
locally constant sheaf on the open subset. -/
def vanishingRestrictionIso (U : Opens X) :
    (coefficientRestriction ℝ U).obj (vanishingSheaf (U : Set X)ᶜ) ≅
      locallyConstantModuleSheaf ℝ (TopCat.of U) := by
  let R : RealSheaf X ⥤ RealSheaf (TopCat.of U) := coefficientRestriction ℝ U
  let a := R.map (vanishingInclusion (U : Set X)ᶜ)
  have h (V : (Opens (TopCat.of U))ᵒᵖ) : IsIso (a.hom.app V) := by
    apply vanishingInclusion_app_isIso
    apply Set.disjoint_left.mpr
    rintro x ⟨u, hu, rfl⟩ hx
    exact hx u.property
  letI (V : (Opens (TopCat.of U))ᵒᵖ) : IsIso (a.hom.app V) := h V
  letI : IsIso a.hom := NatIso.isIso_of_isIso_app _
  letI : IsIso ((TopCat.Sheaf.forget (ModuleCat.{0} ℝ) (TopCat.of U)).map a) :=
    show IsIso a.hom from inferInstance
  letI : IsIso a := isIso_of_fully_faithful (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) (TopCat.of U)) a
  exact asIso a ≪≫ Submission.Obl.hs304_verdier_sphere_line.pullbackLC
    (ι := openInclusion U) (openInclusion_isOpenEmbedding U)

/-- Actual extension by zero of the constant sheaf is the accepted relative
vanishing sheaf, through the canonical open-extension counit. -/
def openConstantVanishingIso (U : Opens X) :
    (openExtensionByZero ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)).obj
        (locallyConstantModuleSheaf ℝ (TopCat.of U)) ≅
      vanishingSheaf (U : Set X)ᶜ := by
  let i := openInclusion U
  let hi := openInclusion_isOpenEmbedding U
  let F := vanishingSheaf (U : Set X)ᶜ
  haveI := Submission.Obl.hs304_semialgebraic_sphere_duality.openExtensionCounit_isIso
    ℝ i hi F (by
      intro x hx
      apply vanishingSheaf_stalk_isZero
      intro hxU
      exact hx ⟨⟨x, hxU⟩, rfl⟩)
  exact (openExtensionByZero ℝ i hi).mapIso (vanishingRestrictionIso U).symm ≪≫
    asIso (Submission.Obl.hs304_semialgebraic_sphere_duality.openExtensionCounit ℝ i hi F)

/-- Vanishing on the empty subset imposes no condition on constant coefficients. -/
def vanishingEmptyIso (X : TopCat.{0}) :
    vanishingSheaf (∅ : Set X) ≅ locallyConstantModuleSheaf ℝ X := by
  let a := vanishingInclusion (∅ : Set X)
  letI (V : (Opens X)ᵒᵖ) : IsIso (a.hom.app V) :=
    vanishingInclusion_app_isIso V.unop (Set.disjoint_empty _)
  letI : IsIso a.hom := NatIso.isIso_of_isIso_app _
  letI : IsIso ((TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X).map a) :=
    show IsIso a.hom from inferInstance
  letI : IsIso a := isIso_of_fully_faithful (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X) a
  exact asIso a

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
