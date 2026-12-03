import Submission.Obl.hs304_compact_cylinder_neutral.DualAdjunction
import Mathlib.CategoryTheory.HomCongr

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory Opposite
open Submission.Lib.HS304CategoricalForms

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C]
  {B : Type u₂} [Category.{v₂} B]
  {D : Duality C} {E : Duality B}

noncomputable section

/-- The Hom equivalence of the specified involution, without choosing an inverse functor. -/
def dualHomEquiv (D : Duality C) (X Y : C) :
    (X ⟶ Y) ≃ (D.obj Y ⟶ D.obj X) where
  toFun := D.map
  invFun := D.preimageMap
  left_inv f := D.map_injective (D.map_preimageMap (D.map f))
  right_inv f := D.map_preimageMap f

/-- The explicit dual of a left adjoint, using the actual involution. -/
def canonicalDualRightAdjoint (L : C ⥤ B) : C ⥤ B :=
  D.functor.rightOp ⋙ L.op ⋙ E.functor

/-- Dualize, use the left adjunction, then dualize again with the specified bidual. -/
def canonicalDualHomEquiv (F : DualityFunctor E D) (L : C ⥤ B)
    (adj : L ⊣ F.functor) (M : B) (A : C) :
    (F.functor.obj M ⟶ A) ≃ (M ⟶ (canonicalDualRightAdjoint (D := D) (E := E) L).obj A) :=
  (dualHomEquiv D (F.functor.obj M) A).trans
    ((Iso.homCongr (Iso.refl (D.obj A)) (F.compare M).symm).trans
      ((adj.homEquiv (D.obj A) (E.obj M)).symm.trans
        ((dualHomEquiv E (L.obj (D.obj A)) (E.obj M)).trans
          (Iso.homCongr (E.eta M).symm (Iso.refl _)))))

@[simp] theorem canonicalDualHomEquiv_apply (F : DualityFunctor E D) (L : C ⥤ B)
    (adj : L ⊣ F.functor) (M : B) (A : C) (g : F.functor.obj M ⟶ A) :
    canonicalDualHomEquiv F L adj M A g = (E.eta M).hom ≫
      E.map ((adj.homEquiv (D.obj A) (E.obj M)).symm
        (D.map g ≫ (F.compare M).inv)) := by
  simp only [canonicalDualHomEquiv, dualHomEquiv, Equiv.trans_apply, Iso.homCongr_apply,
    Iso.refl_inv, Category.id_comp, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    Category.comp_id]
  rfl

theorem canonicalDualHomEquiv_naturality_right (F : DualityFunctor E D) (L : C ⥤ B)
    (adj : L ⊣ F.functor) {M : B} {A A' : C} (g : F.functor.obj M ⟶ A) (q : A ⟶ A') :
    canonicalDualHomEquiv F L adj M A' (g ≫ q) =
      canonicalDualHomEquiv F L adj M A g ≫
        (canonicalDualRightAdjoint (D := D) (E := E) L).map q := by
  simp only [canonicalDualHomEquiv_apply, D.map_comp, Category.assoc]
  rw [adj.homEquiv_naturality_left_symm, E.map_comp]
  rfl

theorem canonicalDualHomEquiv_naturality_left (F : DualityFunctor E D) (L : C ⥤ B)
    (adj : L ⊣ F.functor) {M' M : B} {A : C} (f : M' ⟶ M) (g : F.functor.obj M ⟶ A) :
    canonicalDualHomEquiv F L adj M' A (F.functor.map f ≫ g) =
      f ≫ canonicalDualHomEquiv F L adj M A g := by
  have hc : D.map (F.functor.map f) ≫ (F.compare M').inv =
      (F.compare M).inv ≫ F.functor.map (E.map f) := by
    apply (cancel_epi (F.compare M).hom).mp
    rw [← Category.assoc, ← F.naturality f]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have hm := adj.homEquiv_naturality_right_symm
    (D.map g ≫ (F.compare M).inv) (E.map f)
  simp only [Category.assoc] at hm
  simp only [canonicalDualHomEquiv_apply, D.map_comp, Category.assoc]
  rw [hc, hm, E.map_comp]
  simpa only [Category.assoc] using congrArg
    (fun k => k ≫ E.map ((adj.homEquiv (D.obj A) (E.obj M)).symm
      (D.map g ≫ (F.compare M).inv))) (E.bidual_naturality f).symm

/-- An explicit right adjunction whose mates retain a computable duality formula. -/
def canonicalDualAdjunction (F : DualityFunctor E D) (L : C ⥤ B)
    (adj : L ⊣ F.functor) : F.functor ⊣ canonicalDualRightAdjoint (D := D) (E := E) L :=
  Adjunction.mkOfHomEquiv {
    homEquiv := canonicalDualHomEquiv F L adj
    homEquiv_naturality_left_symm := by
      intro M' M A f g
      apply (canonicalDualHomEquiv F L adj M' A).injective
      rw [Equiv.apply_symm_apply, canonicalDualHomEquiv_naturality_left,
        Equiv.apply_symm_apply]
    homEquiv_naturality_right := canonicalDualHomEquiv_naturality_right F L adj }

@[simp] theorem canonicalDualAdjunction_homEquiv (F : DualityFunctor E D) (L : C ⥤ B)
    (adj : L ⊣ F.functor) :
    (canonicalDualAdjunction F L adj).homEquiv = canonicalDualHomEquiv F L adj := by
  exact Adjunction.mkOfHomEquiv_homEquiv _

/-- Uniqueness of right adjoints preserves their actual Hom equivalences. -/
theorem rightAdjointUniq_mate {F : B ⥤ C} {R R' : C ⥤ B}
    (a : F ⊣ R) (b : F ⊣ R') (M : B) (A : C) (g : F.obj M ⟶ A) :
    a.homEquiv M A g ≫ (Adjunction.rightAdjointUniq a b).hom.app A =
      b.homEquiv M A g := by
  simp only [Adjunction.homEquiv_unit]
  rw [Category.assoc, (Adjunction.rightAdjointUniq a b).hom.naturality,
    ← Category.assoc, Adjunction.unit_rightAdjointUniq_hom_app]

/-- A form gives the explicit relative-duality identification with the dual
of its constant cylinder, for any independently supplied right adjunction. -/
def canonicalRelativeFormIso (F : DualityFunctor E D) (L R : C ⥤ B)
    (a : L ⊣ F.functor) (b : F.functor ⊣ R) (A : D.Form) :
    R.obj A.obj ≅ E.obj (L.obj A.obj) :=
  (Adjunction.rightAdjointUniq b (canonicalDualAdjunction F L a)).app A.obj ≪≫
    E.functor.mapIso (L.mapIso A.pairing).op

/-- The relative form identification comes with its exact mate formula;
this is the map-level content used by the oriented endpoint trace. -/
theorem canonicalRelativeFormIso_mate (F : DualityFunctor E D) (L R : C ⥤ B)
    (a : L ⊣ F.functor) (b : F.functor ⊣ R) (A : D.Form)
    (M : B) (g : F.functor.obj M ⟶ A.obj) :
    b.homEquiv M A.obj g ≫ (canonicalRelativeFormIso F L R a b A).hom =
      canonicalDualHomEquiv F L a M A.obj g ≫ E.map (L.map A.pairing.hom) := by
  change b.homEquiv M A.obj g ≫
    (Adjunction.rightAdjointUniq b (canonicalDualAdjunction F L a)).hom.app A.obj ≫
      E.map (L.map A.pairing.hom) = _
  rw [← Category.assoc, rightAdjointUniq_mate, canonicalDualAdjunction_homEquiv]


end
end Submission.Obl.hs304_compact_cylinder_neutral
