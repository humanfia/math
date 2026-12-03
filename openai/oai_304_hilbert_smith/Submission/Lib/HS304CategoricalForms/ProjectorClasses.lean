-- Adapted from: here:o004
import Submission.Lib.HS304CategoricalForms.FormGroup
import Submission.Lib.HS304CategoricalForms.ProjectorSum

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! The integral class-sum identity for categorical character projectors. -/

namespace Submission.Lib.HS304CategoricalForms

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  (D : Duality C) [D.functor.Additive]

theorem projectorClass_orthogonal_add (A : D.Form) (e f : A.obj ⟶ A.obj)
    (he : e ≫ e = e) (hf : f ≫ f = f)
    (hse : A.SelfAdjoint e) (hsf : A.SelfAdjoint f)
    (hef : e ≫ f = 0) (hfe : f ≫ e = 0) :
    projectorClass D A e he hse + projectorClass D A f hf hsf =
      projectorClass D A (e + f) (A.orthogonal_add_idempotent e f he hf hef hfe)
        (A.add_selfAdjoint e f hse hsf) := by
  have h := formClass_isometry D
    (A.orthogonal_projector_isometry e f he hf hse hsf hef hfe)
  rw [formClass_orthogonal, formClass_orthogonal, formClass_negative] at h
  unfold projectorClass
  calc
    _ = (formClass D (A.projectorForm e he hse) +
        formClass D (A.projectorForm f hf hsf)) + (formClass D A + formClass D A) := by abel
    _ = _ := by rw [h]; abel

theorem projectorClass_finset_sum (A : D.Form) {ι : Type*} (s : Finset ι)
    (e : ι → (A.obj ⟶ A.obj)) (he : ∀ i, e i ≫ e i = e i)
    (hs : ∀ i, A.SelfAdjoint (e i))
    (ho : Pairwise fun i j => e i ≫ e j = 0) :
    projectorClass D A (∑ i ∈ s, e i)
      (A.orthogonal_sum_idempotent s e (fun i _ => he i) (fun _i _ _j _ hij => ho hij))
      (A.sum_selfAdjoint s e (fun i _ => hs i)) =
      ∑ i ∈ s, projectorClass D A (e i) (he i) (hs i) := by
  classical
  have hi (t : Finset ι) : (∑ i ∈ t, e i) ≫ (∑ i ∈ t, e i) = ∑ i ∈ t, e i :=
    A.orthogonal_sum_idempotent t e (fun i _ => he i) (fun _i _ _j _ hij => ho hij)
  have ha (t : Finset ι) : A.SelfAdjoint (∑ i ∈ t, e i) :=
    A.sum_selfAdjoint t e (fun i _ => hs i)
  change projectorClass D A (∑ i ∈ s, e i) (hi s) (ha s) = _
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, projectorClass_zero]
  | @insert a t hat ih =>
    have hleft : e a ≫ (∑ i ∈ t, e i) = 0 := by
      rw [Preadditive.comp_sum]
      apply Finset.sum_eq_zero
      intro i hit
      exact ho (ne_of_mem_of_not_mem hit hat).symm
    have hright : (∑ i ∈ t, e i) ≫ e a = 0 := by
      rw [Preadditive.sum_comp]
      apply Finset.sum_eq_zero
      intro i hit
      exact ho (ne_of_mem_of_not_mem hit hat)
    simp only [Finset.sum_insert hat]
    rw [← projectorClass_orthogonal_add D A (e a) (∑ i ∈ t, e i)
      (he a) (hi t) (hs a) (ha t) hleft hright, ih]

/-- A complete finite orthogonal partition has total character class twice the
original form class. This equality is integral and does not split idempotents. -/
theorem sum_projectorClass (A : D.Form) {ι : Type*} [Fintype ι]
    (e : ι → (A.obj ⟶ A.obj)) (he : ∀ i, e i ≫ e i = e i)
    (hs : ∀ i, A.SelfAdjoint (e i))
    (ho : Pairwise fun i j => e i ≫ e j = 0) (ht : ∑ i, e i = 𝟙 A.obj) :
    (∑ i, projectorClass D A (e i) (he i) (hs i)) = 2 • formClass D A := by
  classical
  have h := projectorClass_finset_sum D A Finset.univ e he hs ho
  simpa only [ht, projectorClass_one] using h.symm

end Submission.Lib.HS304CategoricalForms
