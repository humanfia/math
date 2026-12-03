-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/GlobalPairingBlocks.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
-- Adapted from this LOT tree, o166/x1309, branch x1264-offer-o166,
-- Submission/Obl/hs304_concrete_character_measures/GlobalPairingBlocks.lean.
-- Its former SingularDualTranspose dependency is now the accepted library below.
import Submission.Lib.HS304DualityComponents

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.hs304_concrete_character_measures.Descent.GlobalPairingBlocks

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
    {D : Duality C} {E : Duality B} (F G : DualityFunctor D E)

/-- Transport a possibly singular off-diagonal source pairing through
an arbitrary specified comparison of the two underlying functors. -/
def transportedBlock (κ : F.functor ≅ G.functor) {A A' : C} (p : A ⟶ D.obj A') :
    G.functor.obj A ⟶ E.obj (G.functor.obj A') :=
  (κ.app A).inv ≫ F.functor.map p ≫ (F.compare A').hom ≫ E.map (κ.app A').inv

/-- The ratio stays natural on the ENTIRE original source category. -/
def blockDefect (κ : F.functor ≅ G.functor) (σ : DualityFunctor.CompatibleIso F G) :
    G.functor ≅ G.functor := κ.symm ≪≫ σ.iso

/-- Compatibility controls every pairing block, without requiring a
nonsingular form or symmetry of the source map. -/
theorem transportedBlock_compatible (σ : DualityFunctor.CompatibleIso F G)
    {A A' : C} (p : A ⟶ D.obj A') :
    transportedBlock F G σ.iso p = G.functor.map p ≫ (G.compare A').hom := by
  have hn₀ := σ.iso.hom.naturality p
  change F.functor.map p ≫ (σ.iso.app (D.obj A')).hom =
    (σ.iso.app A).hom ≫ G.functor.map p at hn₀
  have hn : (σ.iso.app A).inv ≫ F.functor.map p ≫
      (σ.iso.app (D.obj A')).hom = G.functor.map p := by
    rw [hn₀]
    simp only [Iso.inv_hom_id_assoc]
  have he : E.map (σ.iso.app A').hom ≫ E.map (σ.iso.app A').inv = 𝟙 _ := by
    rw [← E.map_comp, Iso.inv_hom_id, E.map_id]
  change (σ.iso.app A).inv ≫ F.functor.map p ≫ (F.compare A').hom ≫
    E.map (σ.iso.app A').inv = _
  rw [← σ.coherent A']
  calc
    _ = ((σ.iso.app A).inv ≫ F.functor.map p ≫
        (σ.iso.app (D.obj A')).hom) ≫ (G.compare A').hom ≫
          (E.map (σ.iso.app A').hom ≫ E.map (σ.iso.app A').inv) := by
      simp only [Category.assoc]
    _ = _ := by rw [hn, he, Category.comp_id]

/-- The full canonical-versus-compatible error appears on the two sides
of the block as components of ONE genuine global natural automorphism. -/
theorem transportedBlock_defect (κ : F.functor ≅ G.functor)
    (σ : DualityFunctor.CompatibleIso F G) {A A' : C} (p : A ⟶ D.obj A') :
    transportedBlock F G κ p =
      ((blockDefect F G κ σ).app A).hom ≫
        (G.functor.map p ≫ (G.compare A').hom) ≫
          E.map ((blockDefect F G κ σ).app A').hom := by
  have hd (X : C) : ((blockDefect F G κ σ).app X).hom =
      (κ.app X).inv ≫ (σ.iso.app X).hom := rfl
  rw [← transportedBlock_compatible F G σ p]
  rw [hd, hd]
  simp only [transportedBlock, E.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
  have he : E.map (σ.iso.app A').inv ≫ E.map (σ.iso.app A').hom ≫
      E.map (κ.app A').inv = E.map (κ.app A').inv := by
    rw [← Category.assoc, ← E.map_comp, Iso.hom_inv_id, E.map_id, Category.id_comp]
  rw [he]

section Evaluation

variable {V : Type*} [Category* V] [Preadditive V] [Linear ℝ V] (H : B ⥤ V)
    (κ : F.functor ≅ G.functor) (σ : DualityFunctor.CompatibleIso F G)

/-- If a global comparison and its ACTUAL dual are scalar after H,
all pairing blocks differ by the same product of scalars. -/
theorem map_transportedBlock_eq_smul {A A' : C} (p : A ⟶ D.obj A') (c d : ℝ)
    (hc : H.map ((blockDefect F G κ σ).app A).hom = c • 𝟙 _)
    (hd : H.map (E.map ((blockDefect F G κ σ).app A').hom) = d • 𝟙 _) :
    H.map (transportedBlock F G κ p) =
      (c * d) • H.map (G.functor.map p ≫ (G.compare A').hom) := by
  rw [transportedBlock_defect F G κ σ p]
  simp only [H.map_comp, hc, hd, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id, smul_smul, mul_comm]

/-- A geometric relation between singular pairing blocks survives
canonical composition transport. This only uses global comparison
components; no origin is assigned to an arbitrary regional witness. -/
theorem map_transportedBlock_relation {A A' B₀ B₁ : C}
    (p : A ⟶ D.obj B₀) (p' : A' ⟶ D.obj B₁)
    (l : G.functor.obj A' ⟶ G.functor.obj A)
    (r : G.functor.obj B₁ ⟶ G.functor.obj B₀) (c d : ℝ)
    (hc : ∀ X : C, H.map ((blockDefect F G κ σ).app X).hom = c • 𝟙 _)
    (hd : ∀ X : C, H.map (E.map ((blockDefect F G κ σ).app X).hom) = d • 𝟙 _)
    (h : H.map (l ≫ (G.functor.map p ≫ (G.compare B₀).hom) ≫ E.map r) =
      H.map (G.functor.map p' ≫ (G.compare B₁).hom)) :
    H.map (l ≫ transportedBlock F G κ p ≫ E.map r) =
      H.map (transportedBlock F G κ p') := by
  have hp := map_transportedBlock_eq_smul F G H κ σ p c d (hc A) (hd B₀)
  have hp' := map_transportedBlock_eq_smul F G H κ σ p' c d (hc A') (hd B₁)
  calc
    _ = H.map l ≫ H.map (transportedBlock F G κ p) ≫ H.map (E.map r) := by
      simp only [H.map_comp]
    _ = (c * d) • H.map (l ≫ (G.functor.map p ≫ (G.compare B₀).hom) ≫ E.map r) := by
      rw [hp]
      simp only [H.map_comp, Linear.smul_comp, Linear.comp_smul]
    _ = (c * d) • H.map (G.functor.map p' ≫ (G.compare B₁).hom) := congrArg _ h
    _ = H.map (transportedBlock F G κ p') := hp'.symm

end Evaluation
end
end Submission.hs304_concrete_character_measures.Descent.GlobalPairingBlocks
