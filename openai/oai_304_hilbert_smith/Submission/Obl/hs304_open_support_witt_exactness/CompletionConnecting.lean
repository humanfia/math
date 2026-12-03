import Submission.Obl.hs304_open_support_witt_exactness.ConnectingTranspose

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_open_support_witt_exactness

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt
open scoped ZeroObject

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] (D : Duality C)

local instance completionConnectingLocalInstance1 : D.functor.Additive := D.additive
local instance completionConnectingLocalInstance2 : (categoricalDuality D).functor.CommShift ℤ := D.commShift

omit [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- Normalize the last object of a triangle by biduality to read its
dual connecting arrow as the connecting transpose. -/
theorem connectingTranspose_bidual_pre (T : Triangle C) :
    connectingTranspose D ((D.eta T.obj₃).inv ≫ T.mor₃) = (D.dualTriangle T).mor₃ := by
  let T₀ := Triangle.mk (0 : T.obj₁ ⟶ (0 : C)) (0 : (0 : C) ⟶ T.obj₃) T.mor₃
  let K := connectingTriangle D (D.obj T.obj₃) T.obj₁ ((D.eta T.obj₃).inv ≫ T.mor₃)
  let e : K ≅ T₀ := Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (D.eta T.obj₃).symm (by
      change (0 : T.obj₁ ⟶ (0 : C)) ≫ 𝟙 _ = 𝟙 _ ≫ 0
      simp) (by
      change (0 : (0 : C) ⟶ D.obj (D.obj T.obj₃)) ≫ (D.eta T.obj₃).inv = 𝟙 _ ≫ 0
      simp) (by
      change ((D.eta T.obj₃).inv ≫ T.mor₃) ≫
          (shiftFunctor C (1 : ℤ)).map (𝟙 T.obj₁) = (D.eta T.obj₃).inv ≫ T.mor₃
      rw [(shiftFunctor C (1 : ℤ)).map_id, Category.comp_id])
  have hμ := ((categoricalDuality D).dualTriangleFunctor.map e.hom.op).comm₃
  change (D.dualTriangle T₀).mor₃ ≫
      (shiftFunctor C (1 : ℤ)).map (D.map (D.eta T.obj₃).inv) =
    D.map (𝟙 T.obj₁) ≫ (D.dualTriangle K).mor₃ at hμ
  rw [D.map_id, Category.id_comp] at hμ
  have hη : D.map (D.eta T.obj₃).inv = (D.eta (D.obj T.obj₃)).hom := by
    have h : (D.eta (D.obj T.obj₃)).hom =
        (D.functor.mapIso (D.eta T.obj₃).op).inv :=
      (Iso.comp_hom_eq_id (D.functor.mapIso (D.eta T.obj₃).op)).mp (D.coherence T.obj₃)
    exact h.symm
  change (D.dualTriangle K).mor₃ ≫
    (shiftFunctor C (1 : ℤ)).map (D.eta (D.obj T.obj₃)).inv = _
  rw [← hμ, Category.assoc, ← CategoryTheory.Functor.map_comp, hη,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

omit [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- The symmetric endpoint condition of a selfdual triangle morphism
forces exactly the connecting identity used by the neutral completion. -/
theorem completion_connecting_fixed (T : Triangle C) (φ : T ⟶ D.dualTriangle T)
    (hφ : φ.hom₃ = (D.eta T.obj₃).hom ≫ D.map φ.hom₁) :
    connectingTranspose D ((D.eta T.obj₃).inv ≫ T.mor₃ ≫
      (shiftFunctor C (1 : ℤ)).map φ.hom₁) =
    (D.eta T.obj₃).inv ≫ T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map φ.hom₁ := by
  rw [← Category.assoc (D.eta T.obj₃).inv, connectingTranspose_post_shift,
    connectingTranspose_bidual_pre, Category.assoc, φ.comm₃, hφ]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Complete the surgery connecting map to an actual neutral form, and
extend its endpoint square to an actual morphism of distinguished triangles. -/
theorem neutral_completion_of_triangle [HasBinaryBiproducts C] [Linear ℚ C]
    (hD : D.IsExact) (T : Triangle C) (hT : T ∈ distTriang C)
    (φ : T ⟶ D.dualTriangle T)
    (hφ : φ.hom₃ = (D.eta T.obj₃).hom ≫ D.map φ.hom₁) :
    ∃ (N : D.Form) (n : D.obj T.obj₃ ⟶ N.obj) (f : T.obj₂ ⟶ N.obj),
      N.IsNeutral ∧
      N.lagrangianTriangle (D.obj T.obj₃) n
        ((D.eta T.obj₃).inv ≫ T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map φ.hom₁) ∈ distTriang C ∧
      T.mor₁ ≫ f = φ.hom₁ ≫ n ∧
      T.mor₂ ≫ (D.eta T.obj₃).hom = f ≫ N.pairing.hom ≫ D.map n := by
  let δ := (D.eta T.obj₃).inv ≫ T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map φ.hom₁
  obtain ⟨N, n, hN, _hsd, hneutral⟩ := exists_neutral_of_connecting D hD δ
    (completion_connecting_fixed D T φ hφ)
  let S := N.lagrangianTriangle (D.obj T.obj₃) n δ
  have hc : T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map φ.hom₁ = (D.eta T.obj₃).hom ≫ δ := by
    simp only [δ, Iso.hom_inv_id_assoc]
  obtain ⟨f, hf₁, hf₂⟩ := complete_distinguished_triangle_morphism₂ T S hT hN
    φ.hom₁ (D.eta T.obj₃).hom hc
  exact ⟨N, n, f, hneutral, hN, hf₁, hf₂⟩

end Submission.Obl.hs304_open_support_witt_exactness
