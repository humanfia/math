import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_semialgebraic_sphere_duality.StalkTools
import Mathlib.Topology.Sheaves.Sheafify

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_test_objects

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_semialgebraic_sphere_duality

noncomputable section

variable {X : TopCat.{0}}

/-- The free module presheaf on the representable of an open subset. -/
abbrev freeOpenPresheaf (U : Opens X) : X.Presheaf (ModuleCat.{0} ℝ) :=
  yoneda.obj U ⋙ ModuleCat.free ℝ

/-- The sheaf specified in the canonical basis diagram. -/
def freeOpenSheaf (U : Opens X) : RealSheaf X :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj
    (freeOpenPresheaf U)

/-- Sending each representable generator to one. -/
def freeOpenAugment (U : Opens X) :
    freeOpenPresheaf U ⟶ (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of ℝ ℝ) where
  app V := ModuleCat.freeDesc (M := ModuleCat.of ℝ ℝ) (↾fun _ => (1 : ℝ))
  naturality V W i := by
    apply ModuleCat.free_hom_ext
    intro j
    simp [freeOpenPresheaf]
    change (ModuleCat.freeDesc (M := ModuleCat.of ℝ ℝ) (↾fun _ => (1 : ℝ)))
        (ModuleCat.freeMk (i.unop ≫ j)) =
      (ModuleCat.freeDesc (M := ModuleCat.of ℝ ℝ) (↾fun _ => (1 : ℝ))) (ModuleCat.freeMk j)
    rw [ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
    rfl

lemma freeOpenAugment_app_isIso (U V : Opens X) (h : V ≤ U) :
    IsIso ((freeOpenAugment U).app (op V)) := by
  let e : (freeOpenPresheaf U).obj (op V) ≅ ModuleCat.of ℝ ℝ :=
    { hom := (freeOpenAugment U).app (op V)
      inv := ModuleCat.ofHom (Finsupp.lsingle (homOfLE h))
      hom_inv_id := by
        apply ModuleCat.free_hom_ext
        intro j
        have hj : j = homOfLE h := Subsingleton.elim (α := V ⟶ U) _ _
        change (Finsupp.lsingle (R := ℝ) (M := ℝ) (homOfLE h))
          ((ModuleCat.freeDesc (M := ModuleCat.of ℝ ℝ) (↾fun _ => (1 : ℝ))) (ModuleCat.freeMk j)) = ModuleCat.freeMk j
        rw [ModuleCat.freeDesc_apply, hj]
        rfl
      inv_hom_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        change (ModuleCat.freeDesc (M := ModuleCat.of ℝ ℝ) (↾fun _ : V ⟶ U => (1 : ℝ)))
          (ModuleCat.freeMk (homOfLE h)) = 1
        exact ModuleCat.freeDesc_apply _ _ }
  exact e.isIso_hom

/-- Augmentation is an isomorphism on stalks inside the open set. -/
lemma freeOpenAugment_stalk_isIso (U : Opens X) (x : X) (hx : x ∈ U) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map
      (freeOpenAugment U)) :=
  stalk_map_isIso_of_local (freeOpenAugment U) x U hx
    (fun V hV => freeOpenAugment_app_isIso U V hV)

/-- The free representable presheaf has zero stalk off the represented open. -/
lemma freeOpenPresheaf_stalk_zero (U : Opens X) (x : X) (hx : x ∉ U) :
    IsZero (TopCat.Presheaf.stalk (freeOpenPresheaf U) x) := by
  apply stalk_isZero_of_sections
  intro V hxV
  letI : IsEmpty (V ⟶ U) := ⟨fun f => hx (f.le hxV)⟩
  letI : Subsingleton ((freeOpenPresheaf U).obj (op V)) := by
    change Subsingleton ((V ⟶ U) →₀ ℝ)
    infer_instance
  exact ModuleCat.isZero_of_subsingleton _

/-- The canonical map from the free-on-open sheaf to the ambient constant. -/
def freeOpenToConstant (U : Opens X) : freeOpenSheaf U ⟶ realConstant X :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).map
    (freeOpenAugment U)

/-- Sheafification preserves the augmentation's isomorphism on interior stalks. -/
lemma freeOpenToConstant_stalk_isIso (U : Opens X) (x : X) (hx : x ∈ U) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map
      (freeOpenToConstant U).hom) := by
  let S := TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x
  let J := Opens.grothendieckTopology X
  haveI := freeOpenAugment_stalk_isIso U x hx
  haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x
    (ModuleCat.{0} ℝ) (freeOpenPresheaf U)
  haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x
    (ModuleCat.{0} ℝ) ((Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of ℝ ℝ))
  have he : S.map (toSheafify J (freeOpenPresheaf U)) ≫
      S.map (freeOpenToConstant U).hom =
        S.map (freeOpenAugment U) ≫ S.map
          (toSheafify J ((Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of ℝ ℝ))) := by
    rw [← S.map_comp, ← S.map_comp]
    exact congrArg S.map (toSheafify_naturality J (freeOpenAugment U)).symm
  haveI : IsIso (S.map (toSheafify J (freeOpenPresheaf U)) ≫
      S.map (freeOpenToConstant U).hom) := by
    rw [he]
    infer_instance
  exact IsIso.of_isIso_comp_left (S.map (toSheafify J (freeOpenPresheaf U))) _

/-- The free-on-open sheaf has zero stalk at every point outside its open. -/
lemma freeOpenSheaf_stalk_zero (U : Opens X) (x : X) (hx : x ∉ U) :
    IsZero (sheafStalk X (freeOpenSheaf U) x) := by
  haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x
    (ModuleCat.{0} ℝ) (freeOpenPresheaf U)
  exact (freeOpenPresheaf_stalk_zero U x hx).of_iso
    (asIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map
      (toSheafify (Opens.grothendieckTopology X) (freeOpenPresheaf U)))).symm

end

end Submission.Obl.hs304_ball_basis_test_objects
