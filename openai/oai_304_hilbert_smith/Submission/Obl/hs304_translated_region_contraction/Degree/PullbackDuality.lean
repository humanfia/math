-- Adapted from this LOT tree, o242 (hs304_translated_pole_localization_data), branch x1196
-- at e6f20f1f, file PullbackDuality.lean; only the namespace and module paths are changed.
-- Credits of that file, if any, follow.
import Submission.Lib.HS304SemialgebraicWitt.ExactFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_translated_region_contraction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
    {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
    (F : C ⥤ B) [F.Full] [F.Faithful]
    (D : Duality B) (H : Cᵒᵖ ⥤ C)
    (a : H ⋙ F ≅ F.op ⋙ D.functor)

/-- The image of the transported biduality, including both comparisons. -/
def pullbackBidualImage (X : C) : F.obj X ≅ F.obj (H.obj (op (H.obj (op X)))) :=
  D.eta (F.obj X) ≪≫ D.functor.mapIso (a.app (op X)).op ≪≫
    (a.app (op (H.obj (op X)))).symm

theorem pullbackBidualImage_hom (X : C) :
    (pullbackBidualImage F D H a X).hom =
      (D.eta (F.obj X)).hom ≫ D.map (a.app (op X)).hom ≫
        (a.app (op (H.obj (op X)))).inv := rfl

/-- A dual functor comparison determines actual biduality through a full
faithful functor. -/
def pullbackBidual : 𝟭 C ≅ H.rightOp ⋙ H :=
  NatIso.ofComponents (fun X => F.preimageIso (pullbackBidualImage F D H a X)) (by
    intro X Y f
    apply F.map_injective
    simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
    change F.map f ≫ (pullbackBidualImage F D H a Y).hom =
      (pullbackBidualImage F D H a X).hom ≫ F.map (H.map (H.map f.op).op)
    rw [pullbackBidualImage_hom, pullbackBidualImage_hom]
    have hf : F.map f ≫ (D.eta (F.obj Y)).hom =
        (D.eta (F.obj X)).hom ≫ D.map (D.map (F.map f)) :=
      D.bidual.hom.naturality (F.map f)
    have hn : F.map (H.map f.op) ≫ (a.app (op X)).hom =
        (a.app (op Y)).hom ≫ D.map (F.map f) := a.hom.naturality f.op
    have hh : F.map (H.map (H.map f.op).op) ≫
        (a.app (op (H.obj (op Y)))).hom =
      (a.app (op (H.obj (op X)))).hom ≫ D.map (F.map (H.map f.op)) :=
      a.hom.naturality (H.map f.op).op
    apply (cancel_mono (a.app (op (H.obj (op Y)))).hom).mp
    simp only [Category.assoc]
    rw [← Category.assoc (F.map f) _ _, hf]
    simp only [Category.assoc, Iso.inv_hom_id]
    rw [hh]
    simp only [Iso.inv_hom_id_assoc]
    simpa only [D.map_comp, Category.assoc, Category.comp_id] using
      congrArg (fun z => (D.eta (F.obj X)).hom ≫ D.map z) hn.symm)

theorem map_pullbackBidual (X : C) :
    F.map ((pullbackBidual F D H a).hom.app X) =
      (pullbackBidualImage F D H a X).hom := F.map_preimage _

theorem pullbackBidual_coherent (X : C) :
    (pullbackBidual F D H a).hom.app (H.obj (op X)) ≫
      H.map ((pullbackBidual F D H a).hom.app X).op = 𝟙 _ := by
  apply F.map_injective
  rw [F.map_comp, F.map_id, map_pullbackBidual]
  apply (cancel_mono (a.app (op X)).hom).mp
  rw [Category.assoc]
  have hn : F.map (H.map ((pullbackBidual F D H a).hom.app X).op) ≫
      (a.app (op X)).hom =
    (a.app (op (H.obj (op (H.obj (op X)))))).hom ≫
      D.map (F.map ((pullbackBidual F D H a).hom.app X)) :=
    a.hom.naturality ((pullbackBidual F D H a).hom.app X).op
  rw [hn, map_pullbackBidual, pullbackBidualImage_hom, pullbackBidualImage_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]
  rw [D.map_comp, D.map_comp]
  simp only [Category.assoc]
  rw [← D.map_comp_assoc, Iso.inv_hom_id, D.map_id]
  simp only [Functor.comp_obj, Category.id_comp]
  have he : (a.app (op X)).hom ≫ (D.eta (D.obj (F.obj X))).hom =
      (D.eta (F.obj (H.obj (op X)))).hom ≫
        D.map (D.map (a.app (op X)).hom) :=
    D.bidual.hom.naturality (a.app (op X)).hom
  rw [← Category.assoc, ← he, Category.assoc, D.coherence]
  exact Category.comp_id _

variable [F.Additive] [F.CommShift ℤ]

/-- Pull an actual native duality back through a full faithful functor,
retaining the prescribed comparison on all objects and morphisms. -/
def pullbackDuality : Duality C where
  functor := H
  bidual := pullbackBidual F D H a
  coherence := pullbackBidual_coherent F D H a
  additive := by
    letI := D.additive
    letI : (H ⋙ F).Additive := Functor.additive_of_iso a.symm
    exact Functor.additive_of_comp_faithful H F
  commShift := by
    letI := D.commShift
    exact Functor.CommShift.ofComp a ℤ

/-- The given full faithful functor carries the transported duality by
exactly its original comparison. -/
def pullbackDualityFunctor : DualityFunctor (pullbackDuality F D H a) D where
  functor := F
  comparison := a
  coherent := by
    intro X
    change F.map ((pullbackBidual F D H a).hom.app X) ≫
        (a.app (op (H.obj (op X)))).hom =
      (D.eta (F.obj X)).hom ≫ D.map (a.app (op X)).hom
    rw [map_pullbackBidual, pullbackBidualImage_hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasZeroObject B]
    [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
    [F.IsTriangulated]

/-- Transport keeps the complete signed triangle comparison. -/
def pullbackExactDualityFunctor : ExactDualityFunctor (pullbackDuality F D H a) D where
  functor := F
  comparison := a
  coherent := (pullbackDualityFunctor F D H a).coherent
  additive := inferInstanceAs F.Additive
  commShift := inferInstanceAs (F.CommShift ℤ)
  distinguished := fun T hT => F.map_distinguished T hT
  comparisonShift := by
    letI := D.commShift
    exact Functor.CommShift.ofComp_compatibility a ℤ

theorem pullbackDuality_isExact (hD : D.IsExact) :
    (pullbackDuality F D H a).IsExact := by
  letI : (pullbackExactDualityFunctor F D H a).functor.Full := inferInstanceAs F.Full
  letI : (pullbackExactDualityFunctor F D H a).functor.Faithful := inferInstanceAs F.Faithful
  exact Submission.Lib.HS304SemialgebraicWitt.native_exact_of_full_faithful
    (pullbackExactDualityFunctor F D H a) hD

end

end Submission.Obl.hs304_translated_region_contraction
