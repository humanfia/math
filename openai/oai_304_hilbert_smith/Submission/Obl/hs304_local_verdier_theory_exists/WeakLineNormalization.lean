import Submission.Lib.HS304CategoricalForms.ReflexiveDuality
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Algebra.Ring.Commute
import Mathlib.CategoryTheory.Shift.CommShift

/-! A scalar self-dual line determines a uniform sign normalization of weak
biduality. This changes the evaluation explicitly and keeps its operation. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C : Type*} [Category* C] [Preadditive C]
    (D : Biduality C) [D.functor.Additive]

/-- The explicit opposite sign of a coherent evaluation is coherent. -/
def negatedBiduality : Biduality C where
  functor := D.functor
  evaluation := -D.evaluation
  coherence X := by
    change (-D.evaluation.app (D.obj X)) ≫ D.functor.map (-D.evaluation.app X).op = 𝟙 _
    simp only [op_neg, D.functor.map_neg, neg_comp, comp_neg, neg_neg]
    exact D.coherence X

/-- Negating evaluation does not change its actual invertibility locus. -/
theorem negatedBiduality_reflexive_iff (X : C) :
    (negatedBiduality D).reflexive X ↔ D.reflexive X := by
  let e : X ≅ X := {
    hom := -𝟙 X
    inv := -𝟙 X
    hom_inv_id := by simp
    inv_hom_id := by simp }
  letI : IsIso e.hom := e.isIso_hom
  change IsIso (-D.evaluation.app X) ↔ IsIso (D.evaluation.app X)
  simpa [e, neg_comp] using (isIso_comp_left_iff e.hom (D.evaluation.app X))

/-- A uniform change of evaluation sign preserves every additive comparison square. -/
theorem negatedComparison_coherent {B : Type*} [Category* B] [Preadditive B]
    (E : Biduality B) [E.functor.Additive] (F : C ⥤ B) [F.Additive]
    (e : D.functor ⋙ F ≅ F.op ⋙ E.functor)
    (he : ∀ X : C, F.map (D.evaluation.app X) ≫ (e.app (op (D.obj X))).hom =
      E.evaluation.app (F.obj X) ≫ E.map (e.app (op X)).hom) (X : C) :
    F.map ((negatedBiduality D).evaluation.app X) ≫ (e.app (op (D.obj X))).hom =
      (negatedBiduality E).evaluation.app (F.obj X) ≫ E.map (e.app (op X)).hom := by
  change F.map (-D.evaluation.app X) ≫ _ = (-E.evaluation.app (F.obj X)) ≫ _
  simpa only [F.map_neg, neg_comp, neg_inj] using he X

/-- Weak coherence already makes transposition an involution on pairings. -/
theorem weakPairing_transpose_involutive {X : C} (f : X ⟶ D.obj X) :
    D.evaluation.app X ≫ D.map (D.evaluation.app X ≫ D.map f) = f := by
  have hn : f ≫ D.evaluation.app (D.obj X) =
      D.evaluation.app X ≫ D.map (D.map f) := D.evaluation.naturality f
  calc
    D.evaluation.app X ≫ D.map (D.evaluation.app X ≫ D.map f) =
        (D.evaluation.app X ≫ D.map (D.map f)) ≫ D.map (D.evaluation.app X) := by
      simp only [Biduality.map, op_comp, D.functor.map_comp, Category.assoc]
    _ = (f ≫ D.evaluation.app (D.obj X)) ≫ D.map (D.evaluation.app X) := by rw [← hn]
    _ = f := by
      rw [Category.assoc, D.coherence X]
      change f ≫ 𝟙 (D.obj X) = f
      exact Category.comp_id f

variable (R : Type*) [Field R] [Linear R C]
    (hD : ∀ ⦃X Y : C⦄ (r : R) (f : X ⟶ Y), D.map (r • f) = r • D.map f)

include hD

/-- A self-dual scalar line is symmetric for one of the two explicitly coherent
biduality signs. No invertibility or symmetry of a newly chosen evaluation is assumed. -/
theorem selfdual_scalarLine_form_up_to_sign (X : C) (e : X ≅ D.obj X)
    (hEnd : ∀ f : X ⟶ X, ∃ r : R, f = r • 𝟙 X) :
    (∃ A : D.Form, A.obj = X) ∨ (∃ A : (negatedBiduality D).Form, A.obj = X) := by
  by_cases hX : IsZero X
  · exact Or.inl ⟨⟨X, e, hX.eq_of_src _ _⟩, rfl⟩
  obtain ⟨r, hr⟩ := hEnd ((D.evaluation.app X ≫ D.map e.hom) ≫ e.inv)
  have ht : D.evaluation.app X ≫ D.map e.hom = r • e.hom := by
    apply (cancel_mono e.inv).mp
    simpa [Linear.smul_comp] using hr
  have hs := weakPairing_transpose_involutive D e.hom
  rw [ht, hD, Linear.comp_smul, ht, smul_smul] at hs
  have he0 : e.hom ≠ 0 := by
    intro he
    apply hX
    apply (IsZero.iff_id_eq_zero X).mpr
    rw [← e.hom_inv_id, he, zero_comp]
  have hs0 : (r * r - 1) • e.hom = 0 := by
    rw [sub_smul, one_smul, hs, sub_self]
  have hr1 : r * r = 1 := by
    by_contra hr1
    have hr0 : r * r - 1 ≠ 0 := sub_ne_zero.mpr hr1
    have h := congrArg (fun t : X ⟶ D.obj X => (r * r - 1)⁻¹ • t) hs0
    simp only [smul_smul, inv_mul_cancel₀ hr0, one_smul, smul_zero] at h
    exact he0 h
  rcases mul_self_eq_one_iff.mp hr1 with hr | hr
  · refine Or.inl ⟨⟨X, e, ?_⟩, rfl⟩
    simpa [hr] using ht.symm
  · refine Or.inr ⟨⟨X, e, ?_⟩, rfl⟩
    change e.hom = (-D.evaluation.app X) ≫ D.map e.hom
    rw [neg_comp, ht, hr]
    simp

omit hD

section ShiftSign
variable {A B : Type*} [Category* A] [Category* B] [Preadditive B]
    [HasShift A ℤ] [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive]
    {F G : A ⥤ B} [F.CommShift ℤ] [G.CommShift ℤ]

/-- Negating a specified shift-compatible evaluation preserves its shift equation. -/
theorem natTrans_commShift_neg (α : F ⟶ G) [NatTrans.CommShift α ℤ] :
    NatTrans.CommShift (-α) ℤ := by
  constructor
  intro n
  ext X
  simpa [Functor.map_neg, neg_comp, comp_neg] using
    congrArg Neg.neg (NatTrans.shift_app_comm α n X)

end ShiftSign

end
end Submission.Obl.hs304_local_verdier_theory_exists
