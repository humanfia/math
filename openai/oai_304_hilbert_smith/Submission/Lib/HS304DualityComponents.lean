-- Adapted from: here:o254
-- Submission/Obl/hs304_punctured_deck_transport_descent/DualComponents.lean,
-- session x1308, commit 05915b0b.
import Submission.Lib.HS304DualityComparisons.Natural

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304DualityComponents

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DualityComparisons

noncomputable section

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  {D : Duality C} {E : Duality B} (F : DualityFunctor D E)

/-- The global dual transpose controls the dual component at every object,
using the specified comparison, without a self-dual form on that object. -/
theorem dualityNatEnd_app_compare (τ : F.functor ⟶ F.functor) (A : C) :
    (dualityNatEnd F τ).app (D.obj A) ≫ (F.compare A).hom =
      (F.compare A).hom ≫ E.map (τ.app A) := by
  let a := F.functor.mapIso (D.eta A)
  let e := functorDualBidualIso F (D.obj A)
  let c := F.compare A
  have he : e.hom ≫ E.map a.hom = c.hom := by
    change (F.functor.map (D.eta (D.obj A)).hom ≫
      (F.compare (D.obj (D.obj A))).hom) ≫
        E.map (F.functor.map (D.eta A).hom) = (F.compare A).hom
    rw [Category.assoc, ← F.naturality (D.eta A).hom, ← Category.assoc,
      ← F.functor.map_comp]
    have hD : (D.eta (D.obj A)).hom ≫ D.map (D.eta A).hom = 𝟙 _ := D.coherence A
    rw [hD, F.functor.map_id, Category.id_comp]
  have hc : e.inv ≫ c.hom = E.map a.hom := by
    rw [← he, Iso.inv_hom_id_assoc]
  have ht : E.map (τ.app (D.obj (D.obj A))) ≫ E.map a.hom =
      E.map a.hom ≫ E.map (τ.app A) := by
    simpa only [a, Functor.mapIso_hom, Duality.map_comp] using
      congrArg E.map (τ.naturality (D.eta A).hom)
  change (e.hom ≫ E.map (τ.app (D.obj (D.obj A))) ≫ e.inv) ≫ c.hom =
    c.hom ≫ E.map (τ.app A)
  simp only [Category.assoc]
  rw [hc, ht, ← Category.assoc, he]

/-- The dual component relation applies to an arbitrary off-diagonal
pairing map. Neither source object needs to carry a nonsingular form. -/
theorem dualityNatEnd_app_pairing_map (τ : F.functor ⟶ F.functor)
    (A B : C) (p : A ⟶ D.obj B) :
    (dualityNatEnd F τ).app A ≫ (F.functor.map p ≫ (F.compare B).hom) =
      (F.functor.map p ≫ (F.compare B).hom) ≫ E.map (τ.app B) := by
  rw [← Category.assoc, ← (dualityNatEnd F τ).naturality p, Category.assoc,
    dualityNatEnd_app_compare]
  simp only [Category.assoc]

/-- The same adjoint relation holds for every source pairing map, even a
singular or nonsymmetric one. Compact cutoff matrix elements therefore do
not need to be packaged as nonsingular source forms. -/
theorem dualityNatEnd_app_singular_pairing (τ : F.functor ⟶ F.functor)
    (A : C) (p : A ⟶ D.obj A) :
    (dualityNatEnd F τ).app A ≫ (F.functor.map p ≫ (F.compare A).hom) =
      (F.functor.map p ≫ (F.compare A).hom) ≫ E.map (τ.app A) := by
  rw [← Category.assoc, ← (dualityNatEnd F τ).naturality p, Category.assoc,
    dualityNatEnd_app_compare]
  simp only [Category.assoc]

section Composition

variable {H : Type*} [Category* H] [Preadditive H] [HasShift H ℤ]
  {L : Duality H} (G : DualityFunctor E L)

/-- The comparison with the dual component survives a further specified
duality functor. It need not come from a self-dual source object. -/
theorem map_dualityNatEnd_app_compare (τ : F.functor ⟶ F.functor) (A : C) :
    G.functor.map ((dualityNatEnd F τ).app (D.obj A)) ≫
        ((F.comp G).compare A).hom =
      ((F.comp G).compare A).hom ≫ L.map (G.functor.map (τ.app A)) := by
  change G.functor.map ((dualityNatEnd F τ).app (D.obj A)) ≫
      (G.functor.map (F.compare A).hom ≫ (G.compare (F.functor.obj A)).hom) =
    (G.functor.map (F.compare A).hom ≫ (G.compare (F.functor.obj A)).hom) ≫
      L.map (G.functor.map (τ.app A))
  rw [← Category.assoc, ← G.functor.map_comp, dualityNatEnd_app_compare,
    G.functor.map_comp, Category.assoc, G.naturality (τ.app A)]
  simp only [Category.assoc]

/-- Scalarity of the evaluated global dual transpose controls the actual
dual map, after a further duality functor. The evaluation functor needs
no compatibility with duality or with scalar multiplication. -/
theorem map_dualityNatEnd_dual_scalar
    {V : Type*} [Category* V] [Preadditive V]
    {R : Type*} [Semiring R] [Linear R V] (K : H ⥤ V)
    (τ : F.functor ⟶ F.functor) (A : C) (c : R)
    (h : K.map (G.functor.map ((dualityNatEnd F τ).app (D.obj A))) = c • 𝟙 _) :
    K.map (L.map (G.functor.map (τ.app A))) = c • 𝟙 _ := by
  let e := (F.comp G).compare A
  apply (cancel_epi (K.mapIso e).hom).mp
  change K.map e.hom ≫ K.map (L.map (G.functor.map (τ.app A))) =
    K.map e.hom ≫ (c • 𝟙 _)
  rw [← K.map_comp, ← map_dualityNatEnd_app_compare F G τ A, K.map_comp, h]
  change (c • 𝟙 _) ≫ K.map e.hom = K.map e.hom ≫ (c • 𝟙 _)
  erw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

end Composition

end
end Submission.Lib.HS304DualityComponents
