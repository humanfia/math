import Submission.Lib.HS304SheafWitt.Forms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_compact_form_lift

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  {D : Duality C} {E : Duality B}

/-- A pairing transported along an isomorphism is again symmetric. -/
def transportForm (A : E.Form) {Y : B} (e : Y ≅ A.obj) : E.Form where
  obj := Y
  pairing := e ≪≫ A.pairing ≪≫ E.functor.mapIso e.op
  symmetric := by
    change e.hom ≫ A.pairing.hom ≫ E.map e.hom =
      (E.eta Y).hom ≫ E.map (e.hom ≫ A.pairing.hom ≫ E.map e.hom)
    rw [E.map_comp, E.map_comp]
    have hn : e.hom ≫ (E.eta A.obj).hom =
        (E.eta Y).hom ≫ E.map (E.map e.hom) :=
      E.bidual.hom.naturality e.hom
    calc
      _ = e.hom ≫ ((E.eta A.obj).hom ≫ E.map A.pairing.hom) ≫ E.map e.hom := by
        rw [← A.symmetric]
      _ = _ := by
        simpa only [Category.assoc] using
          congrArg (fun z => z ≫ E.map A.pairing.hom ≫ E.map e.hom) hn

/-- Full faithfulness lifts a symmetric pairing, including its symmetry equation. -/
theorem exists_form_lift (F : DualityFunctor D E)
    [F.functor.Full] [F.functor.Faithful] (A : E.Form) (Y : C)
    (e : F.functor.obj Y ≅ A.obj) :
    ∃ A' : D.Form, Nonempty (A.Isometry (F.mapForm A')) := by
  let p : F.functor.obj Y ≅ E.obj (F.functor.obj Y) := (transportForm A e).pairing
  have hp : p.hom = (E.eta (F.functor.obj Y)).hom ≫ E.map p.hom :=
    (transportForm A e).symmetric
  let q : Y ≅ D.obj Y :=
    F.functor.preimageIso (p ≪≫ (F.compare Y).symm)
  have hq : F.functor.map q.hom ≫ (F.compare Y).hom = p.hom := by
    change F.functor.map (F.functor.preimage _) ≫ _ = _
    rw [Functor.map_preimage]
    change (p.hom ≫ (F.compare Y).inv) ≫ (F.compare Y).hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hsym : q.hom = (D.eta Y).hom ≫ D.map q.hom := by
    apply F.functor.map_injective
    apply (cancel_mono (F.compare Y).hom).1
    calc
      F.functor.map q.hom ≫ (F.compare Y).hom = p.hom := hq
      _ = (E.eta (F.functor.obj Y)).hom ≫ E.map p.hom := hp
      _ = (E.eta (F.functor.obj Y)).hom ≫
          E.map (F.compare Y).hom ≫ E.map (F.functor.map q.hom) := by
        rw [← hq, E.map_comp]
      _ = (F.functor.map (D.eta Y).hom ≫ (F.compare (D.obj Y)).hom) ≫
          E.map (F.functor.map q.hom) := by
        rw [F.coherent Y]
        simp only [Category.assoc]
      _ = _ := by
        rw [Functor.map_comp]
        simp only [Category.assoc, F.naturality q.hom]
  let A' : D.Form := ⟨Y, q, hsym⟩
  refine ⟨A', ⟨{ iso := e.symm, preserves := ?_ }⟩⟩
  change e.inv ≫ (F.functor.map q.hom ≫ (F.compare Y).hom) ≫ E.map e.inv =
    A.pairing.hom
  rw [hq]
  change e.inv ≫ (e.hom ≫ A.pairing.hom ≫ E.map e.hom) ≫ E.map e.inv = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← E.map_comp,
    Iso.inv_hom_id, E.map_id, Category.comp_id]

end Submission.Obl.hs304_compact_form_lift
