import Submission.Obl.hs304_concrete_character_measures.EvaluatedResolvents
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304CategoricalForms

noncomputable section

variable {C B : Type*} [Category* C] [Preadditive C] [Linear ℝ C]
    [Category* B] [Preadditive B] [Linear ℝ B]
    (D : Duality C) [D.functor.Additive] (A : D.Form)
    (F : C ⥤ B) [F.Additive] [F.Linear ℝ]

/-- A full evaluated similitude gives the scaled evaluated adjoint
identity, without assuming evaluation commutes with duality. -/
theorem map_similitude_adjoint (T : A.obj ≅ A.obj) (c : ℝ)
    (hT : F.map (T.hom ≫ A.pairing.hom ≫ D.map T.hom) = c • F.map A.pairing.hom) :
    F.map (T.hom ≫ A.pairing.hom) = c • F.map (A.pairing.hom ≫ D.map T.inv) := by
  have hc : (T.hom ≫ A.pairing.hom ≫ D.map T.hom) ≫ D.map T.inv =
      T.hom ≫ A.pairing.hom := by
    simp only [Category.assoc, ← D.map_comp, Iso.inv_hom_id, D.map_id, Category.comp_id]
  have h := congrArg (fun z => z ≫ F.map (D.map T.inv)) hT
  simpa only [Linear.smul_comp, ← F.map_comp, hc] using h

/-- The resolvent for a scalar similitude is c*T^-1-M^-1. The actual
dual of that operator occurs in the calculation. -/
theorem map_cross_zero_of_similitude_resolvent {X Y : C}
    (hD : ∀ (c : ℝ) (u : End A.obj), D.map (c • u) = c • D.map u)
    (i : X ⟶ A.obj) (j : Y ⟶ A.obj) (T M : A.obj ≅ A.obj) (c : ℝ)
    (hT : F.map (T.hom ≫ A.pairing.hom ≫ D.map T.hom) = c • F.map A.pairing.hom)
    (hM : F.map (M.hom ≫ A.pairing.hom ≫ D.map M.hom) = F.map A.pairing.hom)
    (hi : i ≫ (T.hom - M.hom) = 0) (R : Y ≅ Y)
    (hj : j ≫ (c • T.inv - M.inv) = R.hom ≫ j) :
    F.map (i ≫ A.pairing.hom ≫ D.map j) = 0 := by
  have hT' := map_similitude_adjoint D A F T c hT
  have hM' := map_unitary_adjoint D A F M hM
  apply map_cross_zero_of_invertible_adjoint D A F i j
    (T.hom - M.hom) (c • T.inv - M.inv) ?_ hi R hj
  simpa only [Preadditive.sub_comp, F.map_sub, Duality.Form.map_sub, hD,
    Preadditive.comp_sub, Linear.comp_smul, F.map_smul] using
      congrArg₂ (fun x y => x - y) hT' hM'

/-- If all full-space scaled inverse resolvents are invertible, the
whole evaluated pairing is zero. The cofan is an ACTUAL evaluated
coproduct and its source inclusion is an actual isomorphism. -/
theorem map_pairing_zero_of_similitude_coproduct {ι : Type*} {X : ι → C}
    (hD : ∀ (c : ℝ) (u : End A.obj), D.map (c • u) = c • D.map u)
    (s : Cofan X) (hs : IsColimit (F.mapCocone s))
    (i : s.pt ⟶ A.obj) [IsIso i] (T : A.obj ≅ A.obj)
    (M : ι → (A.obj ≅ A.obj)) (c : ℝ)
    (hT : F.map (T.hom ≫ A.pairing.hom ≫ D.map T.hom) = c • F.map A.pairing.hom)
    (hM : ∀ a, F.map ((M a).hom ≫ A.pairing.hom ≫ D.map (M a).hom) =
      F.map A.pairing.hom)
    (hi : ∀ a, (s.inj a ≫ i) ≫ (T.hom - (M a).hom) = 0)
    (hR : ∀ a, IsIso (c • T.inv - (M a).inv)) : F.map A.pairing.hom = 0 := by
  let R (a : ι) : A.obj ≅ A.obj := by
    letI := hR a
    exact asIso (c • T.inv - (M a).inv)
  have hz := map_cross_zero_of_coproduct D A F s hs i (𝟙 A.obj) (fun a =>
    map_cross_zero_of_similitude_resolvent D A F hD (s.inj a ≫ i) (𝟙 A.obj)
      T (M a) c hT (hM a) (hi a) (R a) (by
        simp only [Category.id_comp, Category.comp_id]
        rfl))
  simp only [D.map_id, Category.comp_id, F.map_comp] at hz
  apply (cancel_epi (F.map i)).1
  simpa only [comp_zero] using hz

/-- Squaring a full evaluated similitude squares its real factor. -/
theorem map_square_similitude (T : A.obj ≅ A.obj) (c : ℝ)
    (hT : F.map (T.hom ≫ A.pairing.hom ≫ D.map T.hom) = c • F.map A.pairing.hom) :
    F.map ((T.hom ≫ T.hom) ≫ A.pairing.hom ≫ D.map (T.hom ≫ T.hom)) =
      (c * c) • F.map A.pairing.hom := by
  calc
    _ = F.map T.hom ≫ F.map (T.hom ≫ A.pairing.hom ≫ D.map T.hom) ≫
        F.map (D.map T.hom) := by simp only [D.map_comp, F.map_comp, Category.assoc]
    _ = F.map T.hom ≫ (c • F.map A.pairing.hom) ≫ F.map (D.map T.hom) := by
      rw [hT]
    _ = c • F.map (T.hom ≫ A.pairing.hom ≫ D.map T.hom) := by
      simp only [Linear.smul_comp, Linear.comp_smul, F.map_comp, Category.assoc]
    _ = _ := by rw [hT, smul_smul]

/-- Off-circle separation forces the scalar's square to be one unless
the entire evaluated pairing vanishes. It deliberately retains the sign. -/
theorem similitude_sq_eq_one_or_pairing_zero {ι : Type*} {X : ι → C}
    (hD : ∀ (c : ℝ) (u : End A.obj), D.map (c • u) = c • D.map u)
    (s : Cofan X) (hs : IsColimit (F.mapCocone s))
    (i : s.pt ⟶ A.obj) [IsIso i] (T : A.obj ≅ A.obj)
    (M : ι → (A.obj ≅ A.obj)) (c : ℝ)
    (hT : F.map (T.hom ≫ A.pairing.hom ≫ D.map T.hom) = c • F.map A.pairing.hom)
    (hM : ∀ a, F.map ((M a).hom ≫ A.pairing.hom ≫ D.map (M a).hom) =
      F.map A.pairing.hom)
    (hi : ∀ a, (s.inj a ≫ i) ≫ (T.hom - (M a).hom) = 0)
    (hR : c * c ≠ 1 → ∀ a, IsIso (c • T.inv - (M a).inv)) :
    c * c = 1 ∨ F.map A.pairing.hom = 0 := by
  by_cases hc : c * c = 1
  · exact Or.inl hc
  · exact Or.inr (map_pairing_zero_of_similitude_coproduct D A F hD s hs i T M c
      hT hM hi (hR hc))

/-- Nonnegativity is sufficient to remove the remaining sign. -/
theorem similitude_preserves_of_nonneg {ι : Type*} {X : ι → C}
    (hD : ∀ (c : ℝ) (u : End A.obj), D.map (c • u) = c • D.map u)
    (s : Cofan X) (hs : IsColimit (F.mapCocone s))
    (i : s.pt ⟶ A.obj) [IsIso i] (T : A.obj ≅ A.obj)
    (M : ι → (A.obj ≅ A.obj)) (c : ℝ) (hc : 0 ≤ c)
    (hT : F.map (T.hom ≫ A.pairing.hom ≫ D.map T.hom) = c • F.map A.pairing.hom)
    (hM : ∀ a, F.map ((M a).hom ≫ A.pairing.hom ≫ D.map (M a).hom) =
      F.map A.pairing.hom)
    (hi : ∀ a, (s.inj a ≫ i) ≫ (T.hom - (M a).hom) = 0)
    (hR : c * c ≠ 1 → ∀ a, IsIso (c • T.inv - (M a).inv)) :
    F.map (T.hom ≫ A.pairing.hom ≫ D.map T.hom) = F.map A.pairing.hom := by
  rcases similitude_sq_eq_one_or_pairing_zero D A F hD s hs i T M c hT hM hi hR with h | h
  · have h1 : c = 1 := by nlinarith
    simpa only [h1, one_smul] using hT
  · simpa only [h, smul_zero] using hT

/-- Eliminate the real unit sign without unfolding any geometric objects. -/
theorem eq_of_nonnegative_similitude_sign {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (x y : V) (c : ℝ) (hc : 0 ≤ c) (h : x = c • y)
    (hs : c * c = 1 ∨ y = 0) : x = y := by
  rcases hs with hs | hz
  · have h1 : c = 1 := by nlinarith
    simpa only [h1, one_smul] using h
  · simpa only [hz, smul_zero] using h

end
end Submission.Obl.hs304_concrete_character_measures
