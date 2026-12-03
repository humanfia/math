-- Adapted from: here:o165
import Submission.Lib.HS304CategoricalForms.DualityFunctor

/-!
# The inverse of an actual equivalence preserving duality
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304PointMiddle

open CategoryTheory Opposite
open Submission.Lib.HS304CategoricalForms

universe v₁ v₂ u₁ u₂
noncomputable section

variable {C : Type u₁} [Category.{v₁} C] {B : Type u₂} [Category.{v₂} B]
  {D : Duality C} {E : Duality B} (F : DualityFunctor D E) [F.functor.IsEquivalence]

/-- Full faithfulness lifts the duality comparison of the inverse functor.
Its counit is the specified counit of the original functor equivalence. -/
def inverseDualityObjectComparison (X : B) :
    F.functor.inv.obj (E.obj X) ≅ D.obj (F.functor.inv.obj X) :=
  F.functor.preimageIso
    ((F.functor.asEquivalence.counitIso.app (E.obj X)) ≪≫
      (E.functor.mapIso (F.functor.asEquivalence.counitIso.app X).op) ≪≫
      (F.compare (F.functor.inv.obj X)).symm)

theorem inverseDualityObjectComparison_hom (X : B) :
    F.functor.map (inverseDualityObjectComparison F X).hom ≫
        (F.compare (F.functor.inv.obj X)).hom =
      (F.functor.asEquivalence.counitIso.app (E.obj X)).hom ≫
        E.map (F.functor.asEquivalence.counitIso.app X).hom := by
  change F.functor.map (F.functor.preimage
    ((F.functor.asEquivalence.counitIso.app (E.obj X)).hom ≫
      E.map (F.functor.asEquivalence.counitIso.app X).hom ≫
      (F.compare (F.functor.inv.obj X)).inv)) ≫ _ = _
  rw [F.functor.map_preimage]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual inverse coefficient functor preserves the original duality
and its biduality, rather than choosing a new duality on its source. -/
def inverseDualityFunctor : DualityFunctor E D where
  functor := F.functor.inv
  comparison := NatIso.ofComponents (fun X => inverseDualityObjectComparison F X.unop) (by
    intro X Y f
    apply F.functor.map_injective
    apply (cancel_mono (F.compare (F.functor.inv.obj Y.unop)).hom).mp
    change F.functor.map (F.functor.inv.map (E.map f.unop) ≫
        (inverseDualityObjectComparison F Y.unop).hom) ≫ _ =
      F.functor.map ((inverseDualityObjectComparison F X.unop).hom ≫
        D.map (F.functor.inv.map f.unop)) ≫ _
    rw [F.functor.map_comp, F.functor.map_comp, Category.assoc,
      inverseDualityObjectComparison_hom, Category.assoc, F.naturality]
    conv_rhs => rw [← Category.assoc, inverseDualityObjectComparison_hom]
    let e := F.functor.asEquivalence.counitIso
    have h₁ := e.hom.naturality (E.map f.unop)
    have h₂ := e.hom.naturality f.unop
    change F.functor.map (F.functor.inv.map (E.map f.unop)) ≫
      e.hom.app (E.obj Y.unop) = e.hom.app (E.obj X.unop) ≫ E.map f.unop at h₁
    change F.functor.map (F.functor.inv.map f.unop) ≫ e.hom.app X.unop =
      e.hom.app Y.unop ≫ f.unop at h₂
    change F.functor.map (F.functor.inv.map (E.map f.unop)) ≫
        (e.hom.app (E.obj Y.unop) ≫ E.map (e.hom.app Y.unop)) =
      (e.hom.app (E.obj X.unop) ≫ E.map (e.hom.app X.unop)) ≫
        E.map (F.functor.map (F.functor.inv.map f.unop))
    rw [← Category.assoc, h₁, Category.assoc, ← E.map_comp,
      Category.assoc, ← E.map_comp, h₂])
  coherent X := by
    apply F.functor.map_injective
    apply (cancel_mono (F.compare (F.functor.inv.obj (E.obj X))).hom).mp
    change F.functor.map (F.functor.inv.map (E.eta X).hom ≫
        (inverseDualityObjectComparison F (E.obj X)).hom) ≫ _ =
      F.functor.map ((D.eta (F.functor.inv.obj X)).hom ≫
        D.map (inverseDualityObjectComparison F X).hom) ≫ _
    rw [F.functor.map_comp, F.functor.map_comp, Category.assoc,
      inverseDualityObjectComparison_hom, Category.assoc, F.naturality]
    conv_rhs => rw [← Category.assoc, F.coherent]
    let e := F.functor.asEquivalence.counitIso
    have h₁ := e.hom.naturality (E.eta X).hom
    change F.functor.map (F.functor.inv.map (E.eta X).hom) ≫
      e.hom.app (E.obj (E.obj X)) = e.hom.app X ≫ (E.eta X).hom at h₁
    change F.functor.map (F.functor.inv.map (E.eta X).hom) ≫
        (e.hom.app (E.obj (E.obj X)) ≫ E.map (e.hom.app (E.obj X))) =
      ((E.eta (F.functor.obj (F.functor.inv.obj X))).hom ≫
        E.map (F.compare (F.functor.inv.obj X)).hom) ≫
          E.map (F.functor.map (inverseDualityObjectComparison F X).hom)
    rw [← Category.assoc, h₁, Category.assoc, Category.assoc, ← E.map_comp,
      inverseDualityObjectComparison_hom, E.map_comp]
    conv_rhs => rw [← Category.assoc, ← E.bidual_naturality]
    simp only [Category.assoc, e, Iso.app_hom]

/-- On actual forms, the counit is an actual isometry with the original
pairing, not just an underlying object isomorphism. -/
def inverseDualityCounitFormIsometry (A : E.Form) :
    (F.mapForm ((inverseDualityFunctor F).mapForm A)).Isometry A where
  iso := F.functor.asEquivalence.counitIso.app A.obj
  preserves := by
    change (F.functor.asEquivalence.counitIso.app A.obj).hom ≫ A.pairing.hom ≫
        E.map (F.functor.asEquivalence.counitIso.app A.obj).hom =
      F.functor.map (F.functor.inv.map A.pairing.hom ≫
        (inverseDualityObjectComparison F A.obj).hom) ≫
          (F.compare (F.functor.inv.obj A.obj)).hom
    rw [F.functor.map_comp, Category.assoc, inverseDualityObjectComparison_hom,
      ← Category.assoc]
    have h := F.functor.asEquivalence.counitIso.hom.naturality A.pairing.hom
    change F.functor.map (F.functor.inv.map A.pairing.hom) ≫
      (F.functor.asEquivalence.counitIso.app (E.obj A.obj)).hom =
        (F.functor.asEquivalence.counitIso.app A.obj).hom ≫ A.pairing.hom at h
    rw [← h, Category.assoc]

/-- The ordinary coefficient comparison reflects actual isometries without
requiring a shift or triangulation on the finite coefficient category. -/
def reflectedDualityIsometry (A A' : D.Form)
    (e : (F.mapForm A).Isometry (F.mapForm A')) : A.Isometry A' := by
  let f := F.functor.preimageIso e.iso
  have hf : F.functor.map f.hom = e.iso.hom := F.functor.map_preimage _
  refine { iso := f, preserves := ?_ }
  apply F.functor.map_injective
  apply (cancel_mono (F.compare A.obj).hom).mp
  rw [F.functor.map_comp, F.functor.map_comp, Category.assoc, Category.assoc,
    F.naturality, hf]
  have he := e.preserves
  change e.iso.hom ≫ (F.functor.map A'.pairing.hom ≫ (F.compare A'.obj).hom) ≫
    E.map e.iso.hom = F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom at he
  simpa only [Category.assoc] using he

end
end Submission.Lib.HS304PointMiddle
