-- Relocated from same-tree o249/x1216, commit0aa98c50, PresentationNaturality.lean.
-- Earlier source credits below are retained.
-- Adapted from same-tree o194/x0832, commit745784e4, PresentationNaturality.lean.
-- Actual-form composition and isometry helpers are imported when needed.
import Submission.Obl.hs304_localization_cone_naturality.PairingPresentation
import Submission.Obl.hs304_contractible_open_witt_surjectivity.SymmetricFractions
import Submission.Obl.hs304_open_core_image_duality.FunctorComparisons

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_localization_cone_naturality.BoundaryDescent

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁] [HasShift C₁ ℤ]
    [HasZeroObject C₁] [∀ n : ℤ, (shiftFunctor C₁ n).Additive]
    [CategoryTheory.Pretriangulated C₁] [CategoryTheory.Limits.HasBinaryBiproducts C₁]
    {B₁ : Type u₂} [Category.{v₂} B₁] [Preadditive B₁] [HasShift B₁ ℤ]
    [HasZeroObject B₁] [∀ n : ℤ, (shiftFunctor B₁ n).Additive]
    [CategoryTheory.Pretriangulated B₁] [CategoryTheory.Limits.HasBinaryBiproducts B₁]
    {C₂ : Type u₃} [Category.{v₃} C₂] [Preadditive C₂] [HasShift C₂ ℤ]
    [HasZeroObject C₂] [∀ n : ℤ, (shiftFunctor C₂ n).Additive]
    [CategoryTheory.Pretriangulated C₂] [CategoryTheory.Limits.HasBinaryBiproducts C₂]
    {B₂ : Type u₄} [Category.{v₄} B₂] [Preadditive B₂] [HasShift B₂ ℤ]
    [HasZeroObject B₂] [∀ n : ℤ, (shiftFunctor B₂ n).Additive]
    [CategoryTheory.Pretriangulated B₂] [CategoryTheory.Limits.HasBinaryBiproducts B₂]
    {D₁ : Duality C₁} {E₁ : Duality B₁} {D₂ : Duality C₂} {E₂ : Duality B₂}

/-- The pairing of an arbitrary symmetric morphism, before requiring
nonsingularity, respects composition of native duality functors. -/
lemma dualityFunctor_comp_pairing (F : DualityFunctor D₁ E₁)
    (H : DualityFunctor E₁ E₂) {X : C₁} (u : X ⟶ D₁.obj X) :
    (F.comp H).functor.map u ≫ ((F.comp H).compare X).hom =
      H.functor.map (F.functor.map u ≫ (F.compare X).hom) ≫
        (H.compare (F.functor.obj X)).hom := by
  simp [DualityFunctor.comp, DualityFunctor.compare, Functor.map_comp, Category.assoc]

/-- A pairing-compatible natural isomorphism compares arbitrary source
symmetric morphisms, including singular ones. -/
lemma dualityFunctor_compatible_pairing {F G : DualityFunctor D₁ E₁}
    (c : F.CompatibleIso G) {X : C₁} (u : X ⟶ D₁.obj X) :
    F.functor.map u ≫ (F.compare X).hom =
      (c.iso.app X).hom ≫ (G.functor.map u ≫ (G.compare X).hom) ≫
        E₁.map (c.iso.app X).hom := by
  rw [← c.coherent X]
  simpa only [Category.assoc, Iso.app_hom] using congrArg
    (fun z => z ≫ (G.compare X).hom ≫ E₁.map (c.iso.app X).hom)
    (c.iso.hom.naturality u)

/-- Transport an actual source presentation through a genuine native
duality-compatible localization square. Its source morphism is the
actual transported singular pairing. -/
noncomputable def PairingPresentation.mapSquare
    (F₁ : ExactDualityFunctor D₁ E₁) (F₂ : ExactDualityFunctor D₂ E₂)
    (G : ExactDualityFunctor D₁ D₂) (H : ExactDualityFunctor E₁ E₂)
    (c : (G.toDualityFunctor.comp F₂.toDualityFunctor).CompatibleIso
      (F₁.toDualityFunctor.comp H.toDualityFunctor))
    {q : E₁.Form} (S : PairingPresentation F₁ q) :
    PairingPresentation F₂ (H.mapForm q) where
  obj := G.functor.obj S.obj
  morphism := G.functor.map S.morphism ≫ (G.compare S.obj).hom
  symmetric := by
    exact (congrArg (fun z => G.functor.map z ≫ (G.compare S.obj).hom) S.symmetric).trans
      (Submission.Obl.hs304_contractible_open_witt_surjectivity.map_pairing_transpose G.toDualityFunctor S.morphism)
  iso := c.iso.app S.obj ≪≫ H.functor.mapIso S.iso
  preserves := by
    calc
      _ = (G.toDualityFunctor.comp F₂.toDualityFunctor).functor.map S.morphism ≫ ((G.toDualityFunctor.comp F₂.toDualityFunctor).compare S.obj).hom :=
        (dualityFunctor_comp_pairing G.toDualityFunctor F₂.toDualityFunctor S.morphism).symm
      _ = (c.iso.app S.obj).hom ≫
          ((F₁.toDualityFunctor.comp H.toDualityFunctor).functor.map S.morphism ≫ ((F₁.toDualityFunctor.comp H.toDualityFunctor).compare S.obj).hom) ≫
            E₂.map (c.iso.app S.obj).hom := dualityFunctor_compatible_pairing c S.morphism
      _ = (c.iso.app S.obj).hom ≫
          (H.functor.map (F₁.functor.map S.morphism ≫ (F₁.compare S.obj).hom) ≫
            (H.compare (F₁.functor.obj S.obj)).hom) ≫ E₂.map (c.iso.app S.obj).hom := by
        rw [dualityFunctor_comp_pairing F₁.toDualityFunctor H.toDualityFunctor]
      _ = _ := by
        rw [S.preserves]
        simp only [Iso.trans_hom, Functor.mapIso_hom, DualityFunctor.mapForm,
          Functor.map_comp, Duality.map_comp, Category.assoc, H.naturality S.iso.hom]

end Submission.Obl.hs304_localization_cone_naturality.BoundaryDescent
