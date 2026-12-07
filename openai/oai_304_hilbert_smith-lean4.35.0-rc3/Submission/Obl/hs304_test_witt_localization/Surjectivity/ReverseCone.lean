-- Adapted from LOT tree oai_304_hilbert_smith, obligation o186, session x0833,
-- commit 2472c500ea975cb0266bc9337ad6bba51ccd2b4d, file Submission/Obl/hs304_contractible_open_witt_surjectivity/ReverseCone.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Lib.HS304TranslatedDuality.Signs
import Submission.Obl.hs304_test_witt_localization.Surjectivity.ConeRepair

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_test_witt_localization.Surjectivity

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection
open Submission.Lib.HS304TranslatedDuality

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]

/-- The explicit neighboring biduality, with the symmetric-cone sign. -/
theorem neighbor_eta_hom (D : Duality C) (hD : D.IsExact) (X : C) :
    ((neighborDuality D hD).eta X).hom =
      -((D.eta X).hom ≫ (dualConnectingIso D).hom.app (op (D.obj X))) := rfl

/-- The underlying neighboring dual map is the shifted original dual map. -/
theorem neighbor_map (D : Duality C) (hD : D.IsExact) {X Y : C} (f : X ⟶ Y) :
    (neighborDuality D hD).map f = (shiftFunctor C (1 : ℤ)).map (D.map f) := rfl

/-- The full neighboring connecting square is exactly the symmetry
condition on its unshifted connecting map. -/
theorem neighbor_connecting_unshift_symmetric (D : Duality C) (hD : D.IsExact)
    {L : C} (r : D.obj L ⟶ L)
    (h : (shiftFunctor C (1 : ℤ)).map r ≫
        (shiftFunctor C (1 : ℤ)).map ((neighborDuality D hD).eta L).hom =
      (dualConnectingIso (neighborDuality D hD)).hom.app (op L) ≫
        (shiftFunctor C (1 : ℤ)).map
          ((neighborDuality D hD).map ((shiftFunctor C (1 : ℤ)).map r))) :
    r ≫ (D.eta L).hom = D.map r := by
  let κ := dualConnectingIso D
  rw [neighborDuality_connecting, neighbor_eta_hom, neighbor_map] at h
  simp only [Functor.map_neg, Preadditive.comp_neg, Preadditive.neg_comp,
    neg_inj, Functor.map_comp, Category.assoc] at h
  have hn := κ.hom.naturality r.op
  change D.map r ≫ κ.hom.app (op (D.obj L)) = κ.hom.app (op L) ≫
    (shiftFunctor C (1 : ℤ)).map (D.map ((shiftFunctor C (1 : ℤ)).map r)) at hn
  have hsn := congrArg (shiftFunctor C (1 : ℤ)).map hn
  simp only [κ, Functor.map_comp] at hsn
  apply (cancel_mono (κ.hom.app (op (D.obj L)))).1
  apply (shiftFunctor C (1 : ℤ)).map_injective
  simpa only [κ, Functor.map_comp, Category.assoc] using h.trans hsn.symm

/-- An unshifted self-dual connecting map gives a symmetric original-degree pairing. -/
theorem connecting_pairing_symmetric (D : Duality C) {L : C} (r : D.obj L ⟶ L)
    (hr : r ≫ (D.eta L).hom = D.map r) :
    -(r ≫ (D.eta L).hom) = (D.eta (D.obj L)).hom ≫ D.map (-(r ≫ (D.eta L).hom)) := by
  calc
    _ = -(D.map r) := congrArg Neg.neg hr
    _ = -((D.eta (D.obj L)).hom ≫ D.map (D.eta L).hom ≫ D.map r) := by
      simpa only [Category.id_comp, Category.assoc] using
        congrArg (fun z => -(z ≫ D.map r)) (D.coherence L).symm
    _ = _ := by
      simp only [Dual.map_neg', D.map_comp, Preadditive.comp_neg,
        Preadditive.neg_comp, Category.assoc]

/-- Reverse a neighboring lagrangian triangle to an actual symmetric
morphism in the original degree. Its cone is the given neighboring form. -/
theorem symmetric_morphism_of_neighbor_lagrangian (D : Duality C) (hD : D.IsExact)
    (B : (neighborDuality D hD).Form) (L : B.Lagrangian) :
    ∃ p : D.obj L.obj ⟶ D.obj (D.obj L.obj),
      p = (D.eta (D.obj L.obj)).hom ≫ D.map p ∧
      Triangle.mk p ((D.eta L.obj).inv ≫ L.inclusion)
        (B.pairing.hom ≫ (neighborDuality D hD).map L.inclusion) ∈ distTriang C ∧
      B.pairing.hom ≫ (neighborDuality D hD).map ((D.eta L.obj).inv ≫ L.inclusion) =
        (B.pairing.hom ≫ (neighborDuality D hD).map L.inclusion) ≫
          (shiftFunctor C (1 : ℤ)).map (D.eta (D.obj L.obj)).hom := by
  let r : D.obj L.obj ⟶ L.obj := (shiftFunctor C (1 : ℤ)).preimage L.connecting
  have hδ : (shiftFunctor C (1 : ℤ)).map r = L.connecting :=
    (shiftFunctor C (1 : ℤ)).map_preimage _
  have hr : r ≫ (D.eta L.obj).hom = D.map r := by
    apply neighbor_connecting_unshift_symmetric D hD r
    rw [hδ]
    have h := L.selfdual
    rw [dualTriangle_mor₃] at h
    exact h
  let p := -(r ≫ (D.eta L.obj).hom)
  have hp : p = (D.eta (D.obj L.obj)).hom ≫ D.map p :=
    connecting_pairing_symmetric D r hr
  have hbase : Triangle.mk (-r) L.inclusion
      (B.pairing.hom ≫ (neighborDuality D hD).map L.inclusion) ∈ distTriang C := by
    apply (Pretriangulated.rotate_distinguished_triangle _).mpr
    change Triangle.mk L.inclusion
      (B.pairing.hom ≫ (neighborDuality D hD).map L.inclusion)
      (-((shiftFunctor C (1 : ℤ)).map (-r))) ∈ distTriang C
    rw [Functor.map_neg, neg_neg, hδ]
    exact L.distinguished
  have hT : Triangle.mk p ((D.eta L.obj).inv ≫ L.inclusion)
      (B.pairing.hom ≫ (neighborDuality D hD).map L.inclusion) ∈ distTriang C := by
    let e : Triangle.mk (-r) L.inclusion
        (B.pairing.hom ≫ (neighborDuality D hD).map L.inclusion) ≅
        Triangle.mk p ((D.eta L.obj).inv ≫ L.inclusion)
          (B.pairing.hom ≫ (neighborDuality D hD).map L.inclusion) :=
      Triangle.isoMk _ _ (Iso.refl _) (D.eta L.obj) (Iso.refl _)
        (by simp [p]) (by simp) (by simp)
    exact isomorphic_distinguished _ hbase _ e.symm
  refine ⟨p, hp, hT, ?_⟩
  have hη : D.map (D.eta L.obj).inv = (D.eta (D.obj L.obj)).hom := by
    apply (cancel_mono (D.map (D.eta L.obj).hom)).1
    rw [← D.map_comp, Iso.hom_inv_id, D.map_id, D.coherence L.obj]
    rfl
  change B.pairing.hom ≫ (shiftFunctor C (1 : ℤ)).map
      (D.map ((D.eta L.obj).inv ≫ L.inclusion)) = _
  rw [D.map_comp, Functor.map_comp, hη]
  simp only [Category.assoc, neighbor_map]

end Submission.Obl.hs304_test_witt_localization.Surjectivity
