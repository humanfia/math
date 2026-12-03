import Submission.Obl.hs304_semialgebraic_sphere_duality.StalkTools
import Submission.Lib.HS304TestTopology.OpenExtension
import Mathlib.Topology.Sheaves.Sheafify

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_semialgebraic_sphere_duality

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite Topology
open Submission.Lib.HS304TestTopology

noncomputable section

variable (R : Type) [Ring R] {X Y : TopCat.{0}} (i : X ⟶ Y) (hi : IsOpenEmbedding i)

/-- Before sheafification, the left Kan extension has zero stalk outside the
open image: every neighbourhood there has an empty section-index category. -/
lemma openLan_stalk_zero (F : X.Presheaf (ModuleCat.{0} R))
    (y : Y) (hy : y ∉ Set.range i) :
    IsZero (Presheaf.stalk (hi.functor.op.lan.obj F) y) := by
  apply stalk_isZero_of_sections
  intro V hyV
  letI : IsEmpty (CostructuredArrow hi.functor.op (op V)) := ⟨fun a => by
    obtain ⟨x, _, hxy⟩ := a.hom.unop.le hyV
    exact hy ⟨x, hxy⟩⟩
  exact (hi.functor.op.isPointwiseLeftKanExtensionLeftKanExtensionUnit F (op V)).isZero_pt
    (Functor.isZero _ (fun a => isEmptyElim a))

/-- The ordinary Kan-extension counit is an isomorphism on stalks in the
open image. -/
lemma openLan_counit_stalk_isIso (F : Y.Presheaf (ModuleCat.{0} R))
    (x : X) :
    IsIso ((Presheaf.stalkFunctor (ModuleCat R) (i x)).map
      ((hi.functor.op.lanAdjunction (ModuleCat R)).counit.app F)) := by
  letI : Mono i := (TopCat.mono_iff_injective i).mpr hi.injective
  apply stalk_map_isIso_of_local _ (i x) (hi.functor.obj ⊤)
    (Set.mem_image_of_mem i (show x ∈ (⊤ : Opens X) from trivial))
  intro V hV
  let O := (Opens.map i).obj V
  have hO : hi.functor.obj O = V := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hy
      obtain ⟨a, _, rfl⟩ := hV hy
      exact ⟨a, hy, rfl⟩
  haveI : IsIso (((hi.functor.op.lanAdjunction (ModuleCat R)).counit.app F).app
      (hi.functor.op.obj (op O))) :=
    isIso_of_hom_comp_eq_id _
      (hi.functor.op.lanUnit_app_app_lanAdjunction_counit_app_app F (op O))
  rw [← hO]
  exact (inferInstance : IsIso
    (((hi.functor.op.lanAdjunction (ModuleCat R)).counit.app F).app
      (hi.functor.op.obj (op O))))

/-- The canonical map from extension by zero of the actual restriction. -/
def openExtensionCounit (F : Y.Sheaf (ModuleCat.{0} R)) :
    (openExtensionByZero R i hi).obj ((hi.sheafPullback (ModuleCat R)).obj F) ⟶ F :=
  ObjectProperty.homMk (sheafifyLift (Opens.grothendieckTopology Y)
    ((hi.functor.op.lanAdjunction (ModuleCat R)).counit.app F.obj) F.property)

/-- A sheaf with zero stalks outside an open subspace is recovered by actual
extension by zero of its actual restriction. -/
theorem openExtensionCounit_isIso (F : Y.Sheaf (ModuleCat.{0} R))
    (hF : ∀ y : Y, y ∉ Set.range i → IsZero (Presheaf.stalk F.obj y)) :
    IsIso (openExtensionCounit R i hi F) := by
  let P := hi.functor.op.lan.obj (hi.functor.op ⋙ F.obj)
  let c := (hi.functor.op.lanAdjunction (ModuleCat R)).counit.app F.obj
  have hc : ∀ y : Y, IsIso ((Presheaf.stalkFunctor (ModuleCat R) y).map c) := by
    intro y
    by_cases hy : y ∈ Set.range i
    · obtain ⟨x, rfl⟩ := hy
      exact openLan_counit_stalk_isIso R i hi F.obj x
    · exact (openLan_stalk_zero R i hi _ y hy).isIso (hF y hy) _
  letI : ∀ y : Y, IsIso ((Presheaf.stalkFunctor (ModuleCat R) y).map
      (openExtensionCounit R i hi F).hom) := fun y => by
    let S := Presheaf.stalkFunctor (ModuleCat R) y
    haveI : IsIso (S.map (toSheafify (Opens.grothendieckTopology Y) P)) :=
      Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (ModuleCat R) P
    haveI : IsIso (S.map c) := hc y
    have he : S.map (toSheafify (Opens.grothendieckTopology Y) P) ≫
        S.map (openExtensionCounit R i hi F).hom = S.map c := by
      rw [← S.map_comp]
      exact congrArg S.map (toSheafify_sheafifyLift
        (Opens.grothendieckTopology Y) c F.property)
    haveI : IsIso (S.map (toSheafify (Opens.grothendieckTopology Y) P) ≫
        S.map (openExtensionCounit R i hi F).hom) := by
      rw [he]
      infer_instance
    exact IsIso.of_isIso_comp_left
      (S.map (toSheafify (Opens.grothendieckTopology Y) P))
      (S.map (openExtensionCounit R i hi F).hom)
  exact Presheaf.isIso_of_stalkFunctor_map_iso _

/-- Interior isomorphisms extend uniquely when both sheaves have zero stalks
on the closed complement. -/
def iso_of_openRestriction (F G : Y.Sheaf (ModuleCat.{0} R))
    (hF : ∀ y : Y, y ∉ Set.range i → IsZero (Presheaf.stalk F.obj y))
    (hG : ∀ y : Y, y ∉ Set.range i → IsZero (Presheaf.stalk G.obj y))
    (e : (hi.sheafPullback (ModuleCat R)).obj F ≅
      (hi.sheafPullback (ModuleCat R)).obj G) : F ≅ G := by
  letI := openExtensionCounit_isIso R i hi F hF
  letI := openExtensionCounit_isIso R i hi G hG
  exact (asIso (openExtensionCounit R i hi F)).symm ≪≫
    (openExtensionByZero R i hi).mapIso e ≪≫ asIso (openExtensionCounit R i hi G)

end
end Submission.Obl.hs304_semialgebraic_sphere_duality
