-- Adapted from LOT tree oai_304_hilbert_smith, obligation o238, session x0851,
-- commit d8a80319012a12eaf8b3472bda8bc7309a5ba842, file Submission/Obl/hs304_localization_sublagrangian_reduction/SplitTriangles.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Lib.HS304SheafWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_test_witt_localization.Reduction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- On a split lagrangian triangle, a comparison preserving the first two
components has an invertible third component. -/
theorem split_lagrangian_comparison_isIso {D : Duality C} (A : D.Form)
    (L : A.Lagrangian) (hL : L.connecting = 0)
    {M : C} (p : A.obj ⟶ M) (δ : M ⟶ L.obj⟦(1 : ℤ)⟧)
    (hT : Triangle.mk L.inclusion p δ ∈ distTriang C) (hδ : δ = 0)
    (c : M ⟶ D.obj L.obj)
    (hc : p ≫ c = A.pairing.hom ≫ D.map L.inclusion) : IsIso c := by
  let f : Triangle.mk L.inclusion p δ ⟶
      A.lagrangianTriangle L.obj L.inclusion L.connecting := {
    hom₁ := 𝟙 _
    hom₂ := 𝟙 _
    hom₃ := c
    comm₁ := by simp
    comm₂ := by simpa only [Triangle.mk_mor₂, Category.id_comp] using hc
    comm₃ := by simp [hδ, hL] }
  exact isIso₃_of_isIso₁₂ f hT L.distinguished
    (by dsimp [f]; infer_instance) (by dsimp [f]; infer_instance)

variable {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B]

/-- If an isotropic inclusion becomes a split lagrangian after an exact
duality functor, every completed right-hand pairing comparison is inverted.
This supplies the denominator whose cone is the reduced object. -/
theorem map_comparison_isIso_of_split_lagrangian
    {D : Duality C} {E : Duality B} (F : ExactDualityFunctor D E)
    (A : D.Form) {L M : C} (i : L ⟶ A.obj) (p : A.obj ⟶ M)
    (δ : M ⟶ L⟦(1 : ℤ)⟧)
    (hT : Triangle.mk i p δ ∈ distTriang C)
    (hL : (F.toDualityFunctor.mapForm A).lagrangianTriangle
      (F.functor.obj L) (F.functor.map i) 0 ∈ distTriang B)
    (c : M ⟶ D.obj L) (hc : p ≫ c = A.pairing.hom ≫ D.map i) :
    IsIso (F.functor.map c) := by
  let := F.commShift
  let : F.functor.Additive := F.additive
  let T := F.functor.mapTriangle.obj (Triangle.mk i p δ)
  have hFT : T ∈ distTriang B := F.distinguished _ hT
  have hmono : Mono (F.functor.map i) :=
    (Triangle.mk (F.functor.map i)
      ((F.toDualityFunctor.mapForm A).pairing.hom ≫ E.map (F.functor.map i)) 0).mono₁ hL rfl
  have hδ : T.mor₃ = 0 := T.mor₃_eq_zero_of_mono₁ hFT hmono
  let f : T ⟶ (F.toDualityFunctor.mapForm A).lagrangianTriangle
      (F.functor.obj L) (F.functor.map i) 0 := {
    hom₁ := 𝟙 _
    hom₂ := 𝟙 _
    hom₃ := F.functor.map c ≫ (F.toDualityFunctor.compare L).hom
    comm₁ := by
      change F.functor.map i ≫ 𝟙 _ = 𝟙 _ ≫ F.functor.map i
      simp only [Category.comp_id, Category.id_comp]
    comm₂ := by
      change F.functor.map p ≫ (F.functor.map c ≫
          (F.toDualityFunctor.compare L).hom) = 𝟙 _ ≫
          (F.functor.map A.pairing.hom ≫ (F.toDualityFunctor.compare A.obj).hom) ≫
            E.map (F.functor.map i)
      rw [← Category.assoc, ← F.functor.map_comp, hc, F.functor.map_comp,
        Category.assoc, F.toDualityFunctor.naturality i, Category.id_comp]
      exact (Category.assoc _ _ _).symm
    comm₃ := by
      change T.mor₃ ≫ (shiftFunctor B (1 : ℤ)).map (𝟙 _) = _ ≫ 0
      simp only [hδ, zero_comp, comp_zero] }
  have h : IsIso (F.functor.map c ≫ (F.toDualityFunctor.compare L).hom) :=
    isIso₃_of_isIso₁₂ f hFT hL
      (by change IsIso (𝟙 (F.functor.obj L)); infer_instance)
      (by change IsIso (𝟙 (F.functor.obj A.obj)); infer_instance)
  let := h
  exact IsIso.of_isIso_comp_right _ (F.toDualityFunctor.compare L).hom

end Submission.Obl.hs304_test_witt_localization.Reduction
