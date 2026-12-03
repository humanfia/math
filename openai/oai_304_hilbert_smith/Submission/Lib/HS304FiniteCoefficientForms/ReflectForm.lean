-- Adapted from: here:o200
-- Finite coefficient and reflection helpers developed by x0769.
import Submission.Lib.HS304CategoricalForms.DualityFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304FiniteCoefficientForms

open CategoryTheory Opposite
open Submission.Lib.HS304CategoricalForms

universe v₁ v₂ u₁ u₂

noncomputable section

variable {C : Type u₁} [Category.{v₁} C] {B : Type u₂} [Category.{v₂} B]
  {D : Duality C} {E : Duality B}

/-- Change the underlying object of a symmetric form by an actual isomorphism. -/
def pullbackCoefficientForm (A : E.Form) {M : B} (e : M ≅ A.obj) : E.Form where
  obj := M
  pairing := e ≪≫ A.pairing ≪≫ E.functor.mapIso e.op
  symmetric := by
    change e.hom ≫ A.pairing.hom ≫ E.map e.hom =
      (E.eta M).hom ≫ E.map (e.hom ≫ A.pairing.hom ≫ E.map e.hom)
    calc
      _ = e.hom ≫ (E.eta A.obj).hom ≫ E.map A.pairing.hom ≫ E.map e.hom := by
        simpa only [Category.assoc] using
          congrArg (fun f => e.hom ≫ f ≫ E.map e.hom) A.symmetric
      _ = (E.eta M).hom ≫ E.map (E.map e.hom) ≫
          E.map A.pairing.hom ≫ E.map e.hom := by
        rw [← Category.assoc, ← Category.assoc, E.bidual_naturality e.hom]
        simp only [Category.assoc]
      _ = _ := by simp only [E.map_comp, Category.assoc]

def pullbackCoefficientFormIsometry (A : E.Form) {M : B} (e : M ≅ A.obj) :
    (pullbackCoefficientForm A e).Isometry A where
  iso := e
  preserves := rfl

variable (F : DualityFunctor D E) [F.functor.Full] [F.functor.Faithful]

/-- Full faithfulness lifts a symmetric pairing whose underlying object is
an actual image. The duality comparison fixes both its pairing and biduality. -/
def reflectedCoefficientForm (V : C)
    (b : F.functor.obj V ≅ E.obj (F.functor.obj V))
    (hb : b.hom = (E.eta (F.functor.obj V)).hom ≫ E.map b.hom) : D.Form := by
  let a : V ≅ D.obj V := F.functor.preimageIso (b ≪≫ (F.compare V).symm)
  have ha : F.functor.map a.hom = b.hom ≫ (F.compare V).inv :=
    F.functor.map_preimage _
  have hab : F.functor.map a.hom ≫ (F.compare V).hom = b.hom := by
    rw [ha, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine { obj := V, pairing := a, symmetric := ?_ }
  apply F.functor.map_injective
  apply (cancel_mono (F.compare V).hom).mp
  have hc : F.functor.map ((D.eta V).hom ≫ D.map a.hom) ≫ (F.compare V).hom =
      (E.eta (F.functor.obj V)).hom ≫ E.map
        (F.functor.map a.hom ≫ (F.compare V).hom) := by
    rw [F.functor.map_comp, Category.assoc, F.naturality a.hom,
      ← Category.assoc, F.coherent V, Category.assoc, ← E.map_comp]
  rw [hc, hab]
  exact hb

/-- Reflection gives the original form on an image object up to isometry. -/
def reflectedCoefficientFormIsometry (V : C) (A : E.Form)
    (e : F.functor.obj V ≅ A.obj) :
    (F.mapForm (reflectedCoefficientForm F V
      (pullbackCoefficientForm A e).pairing (pullbackCoefficientForm A e).symmetric)).Isometry A := by
  let A' := pullbackCoefficientForm A e
  let L := reflectedCoefficientForm F V A'.pairing A'.symmetric
  have hp : (F.mapForm L).pairing.hom = A'.pairing.hom := by
    change F.functor.map (F.functor.preimage
      (A'.pairing.hom ≫ (F.compare V).inv)) ≫ (F.compare V).hom = A'.pairing.hom
    rw [F.functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨e, ?_⟩
  exact hp.symm

end
end Submission.Lib.HS304FiniteCoefficientForms
