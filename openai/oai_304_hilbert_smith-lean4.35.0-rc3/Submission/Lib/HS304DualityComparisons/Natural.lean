-- Adapted from: here:o254
-- Adapted from this LOT tree, o239/x1230, commit 60a75db4,
-- Submission/Obl/hs304_native_orbit_generator_isometry/AdjointNaturalEnd.lean.
import Submission.Lib.HS304SheafWitt.Forms

/-! Adjoint natural endomorphisms of a duality-preserving functor.
The construction formalizes the observation in o239/x1202's 2026-10-27
handoff: taking the form adjoint at a self-dual object still comes from a
natural endomorphism on the entire source category. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304DualityComparisons

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  {D : Duality C} {E : Duality B} (F : DualityFunctor D E)

/-- The canonical presentation of the dual of the image of a dual object. -/
def functorDualBidualIso (A : C) :
    F.functor.obj A ≅ E.obj (F.functor.obj (D.obj A)) :=
  F.functor.mapIso (D.eta A) ≪≫ F.compare (D.obj A)

theorem functorDualBidualIso_naturality {A A' : C} (f : A ⟶ A') :
    F.functor.map f ≫ (functorDualBidualIso F A').hom =
      (functorDualBidualIso F A).hom ≫ E.map (F.functor.map (D.map f)) := by
  have h : f ≫ (D.eta A').hom = (D.eta A).hom ≫ D.map (D.map f) :=
    D.bidual.hom.naturality f
  simp only [functorDualBidualIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc,
    F.naturality (D.map f)]
  simp only [Category.assoc]

/-- The dual transpose of a natural endomorphism, transported back to
the same functor by its specified duality comparisons. -/
def dualityNatEnd (τ : F.functor ⟶ F.functor) : F.functor ⟶ F.functor where
  app A := (functorDualBidualIso F A).hom ≫ E.map (τ.app (D.obj A)) ≫
    (functorDualBidualIso F A).inv
  naturality {A A'} f := by
    let a := functorDualBidualIso F A
    let b := functorDualBidualIso F A'
    have ht : E.map (τ.app (D.obj A)) ≫ E.map (F.functor.map (D.map f)) =
        E.map (F.functor.map (D.map f)) ≫ E.map (τ.app (D.obj A')) := by
      simpa only [Duality.map_comp] using
        congrArg E.map (τ.naturality (D.map f))
    have he := functorDualBidualIso_naturality F f
    change F.functor.map f ≫ b.hom =
      a.hom ≫ E.map (F.functor.map (D.map f)) at he
    apply (cancel_mono b.hom).1
    change (F.functor.map f ≫
        (b.hom ≫ E.map (τ.app (D.obj A')) ≫ b.inv)) ≫ b.hom =
      ((a.hom ≫ E.map (τ.app (D.obj A)) ≫ a.inv) ≫ F.functor.map f) ≫ b.hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, he]
    simp only [Category.assoc]
    rw [← ht]
    simp only [Iso.inv_hom_id_assoc]

/-- A mapped symmetric pairing factors through the canonical bidual
presentation, with no choice of another compatible isomorphism. -/
theorem mapForm_pairing_dualBidual (A : D.Form) :
    (F.mapForm A).pairing.hom = (functorDualBidualIso F A.obj).hom ≫
      E.map (F.functor.map A.pairing.hom) := by
  change F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom = _
  calc
    F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom =
        F.functor.map ((D.eta A.obj).hom ≫ D.map A.pairing.hom) ≫
          (F.compare A.obj).hom := congrArg (fun z => F.functor.map z ≫ _) A.symmetric
    _ = _ := by
      rw [Functor.map_comp, Category.assoc, F.naturality A.pairing.hom]
      simp only [functorDualBidualIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]

/-- At every form, the dual transpose is exactly the form adjoint of
the original component. -/
theorem dualityNatEnd_app_pairing (τ : F.functor ⟶ F.functor) (A : D.Form) :
    (dualityNatEnd F τ).app A.obj ≫ (F.mapForm A).pairing.hom =
      (F.mapForm A).pairing.hom ≫ E.map (τ.app A.obj) := by
  have ht : E.map (τ.app (D.obj A.obj)) ≫ E.map (F.functor.map A.pairing.hom) =
      E.map (F.functor.map A.pairing.hom) ≫ E.map (τ.app A.obj) := by
    simpa only [Duality.map_comp] using congrArg E.map (τ.naturality A.pairing.hom)
  rw [mapForm_pairing_dualBidual]
  simp only [dualityNatEnd, Category.assoc, Iso.inv_hom_id_assoc]
  rw [ht]

theorem dualityNatEnd_app_eq_adjoint (τ : F.functor ⟶ F.functor) (A : D.Form) :
    (dualityNatEnd F τ).app A.obj = (F.mapForm A).pairing.hom ≫
      E.map (τ.app A.obj) ≫ (F.mapForm A).pairing.inv := by
  apply (cancel_mono (F.mapForm A).pairing.hom).1
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact dualityNatEnd_app_pairing F τ A

/-- A duality-preserving functor carries the literal form adjoint to
the literal adjoint for its mapped pairing. -/
theorem mapForm_adjoint (A : D.Form) (u : End A.obj) :
    F.functor.map (A.pairing.hom ≫ D.map u ≫ A.pairing.inv) =
      (F.mapForm A).pairing.hom ≫ E.map (F.functor.map u) ≫
        (F.mapForm A).pairing.inv := by
  change F.functor.map (A.pairing.hom ≫ D.map u ≫ A.pairing.inv) =
    (F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom) ≫
      E.map (F.functor.map u) ≫
        ((F.compare A.obj).inv ≫ F.functor.map A.pairing.inv)
  have h := congrArg
    (fun z => F.functor.map A.pairing.hom ≫ z ≫
      (F.compare A.obj).inv ≫ F.functor.map A.pairing.inv) (F.naturality u)
  simpa only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc] using h

section FullyFaithful

variable {H : Type*} [Category* H] (J : B ⥤ H) [J.Full] [J.Faithful]
  {G : C ⥤ H} (e : F.functor ⋙ J ≅ G)

/-- Lift the literal conjugated natural transformation through the full
inclusion. This uses Mathlib's full whiskering functor. -/
def preimageConjugateNatEnd (τ : G ⟶ G) : F.functor ⟶ F.functor :=
  ((Functor.whiskeringRight C B H).obj J).preimage (e.hom ≫ τ ≫ e.inv)

theorem preimageConjugateNatEnd_map (τ : G ⟶ G) (A : C) :
    J.map ((preimageConjugateNatEnd F J e τ).app A) =
      (e.app A).hom ≫ τ.app A ≫ (e.app A).inv := by
  exact congrArg (fun η => η.app A)
    (((Functor.whiskeringRight C B H).obj J).map_preimage (e.hom ≫ τ ≫ e.inv))

def preimageConjugateNatIso (τ : G ≅ G) : F.functor ≅ F.functor :=
  ((Functor.whiskeringRight C B H).obj J).preimageIso (e ≪≫ τ ≪≫ e.symm)

theorem preimageConjugateNatIso_map (τ : G ≅ G) (A : C) :
    J.map ((preimageConjugateNatIso F J e τ).app A).hom =
      (e.app A).hom ≫ (τ.app A).hom ≫ (e.app A).inv := by
  exact preimageConjugateNatEnd_map F J e τ.hom A

end FullyFaithful

end
end Submission.Lib.HS304DualityComparisons
