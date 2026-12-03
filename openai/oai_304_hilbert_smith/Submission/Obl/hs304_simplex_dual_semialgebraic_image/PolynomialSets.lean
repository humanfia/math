-- Adapted from o172, session x0629, commits d164f8c through 04079a3,
-- Submission/Obl/hs304_semialgebraic_sphere_duality/PolynomialSets.lean. All proofs written in this workspace.
import Submission.Lib.HS304SphereWittInputs

set_option autoImplicit false

namespace Submission.Obl.hs304_simplex_dual_semialgebraic_image

open Set MvPolynomial
open Submission.Lib.HS304SphereWittInputs

namespace PolynomialSets

variable {ι κ : Type}

lemma univ : PolynomialSet ι (Set.univ : Set (ι → ℝ)) := by
  simpa using (PolynomialSet.positive (1 : MvPolynomial ι ℝ))

lemma empty : PolynomialSet ι (∅ : Set (ι → ℝ)) := by
  simpa using (PolynomialSet.positive (0 : MvPolynomial ι ℝ))

lemma nonnegative (p : MvPolynomial ι ℝ) :
    PolynomialSet ι {x | 0 ≤ MvPolynomial.eval x p} := by
  simpa only [Set.compl_ofPred, map_neg, neg_pos, not_lt] using
    (PolynomialSet.positive (-p)).compl

lemma zero (p : MvPolynomial ι ℝ) :
    PolynomialSet ι {x | MvPolynomial.eval x p = 0} := by
  have h := (nonnegative p).inter (nonnegative (-p))
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, map_neg, neg_nonneg]
  exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩

lemma equal (p q : MvPolynomial ι ℝ) :
    PolynomialSet ι {x | MvPolynomial.eval x p = MvPolynomial.eval x q} := by
  simpa only [map_sub, sub_eq_zero] using zero (p - q)

lemma finite_iInter {α : Type} (s : Finset α) (t : α → Set (ι → ℝ))
    (ht : ∀ a ∈ s, PolynomialSet ι (t a)) :
    PolynomialSet ι (⋂ a ∈ s, t a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using univ (ι := ι)
  | @insert a s ha ih =>
      simpa only [Finset.mem_insert, Set.iInter_iInter_eq_or_left] using
        (ht a (Finset.mem_insert_self _ _)).inter
          (ih (fun b hb => ht b (Finset.mem_insert_of_mem hb)))

lemma finite_iUnion {α : Type} (s : Finset α) (t : α → Set (ι → ℝ))
    (ht : ∀ a ∈ s, PolynomialSet ι (t a)) :
    PolynomialSet ι (⋃ a ∈ s, t a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using empty (ι := ι)
  | @insert a s ha ih =>
      simpa only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left] using
        (ht a (Finset.mem_insert_self _ _)).union
          (ih (fun b hb => ht b (Finset.mem_insert_of_mem hb)))

lemma all [Fintype κ] (t : κ → Set (ι → ℝ))
    (ht : ∀ a, PolynomialSet ι (t a)) :
    PolynomialSet ι {x | ∀ a, x ∈ t a} := by
  convert finite_iInter Finset.univ t (fun a _ => ht a) using 1
  ext x
  simp

lemma exists_mem [Fintype κ] (t : κ → Set (ι → ℝ))
    (ht : ∀ a, PolynomialSet ι (t a)) :
    PolynomialSet ι {x | ∃ a, x ∈ t a} := by
  convert finite_iUnion Finset.univ t (fun a _ => ht a) using 1
  ext x
  simp

/-- Substitution of polynomial coordinate functions preserves the literal
Boolean-polynomial definition. -/
lemma preimage (q : ι → MvPolynomial κ ℝ) {s : Set (ι → ℝ)}
    (hs : PolynomialSet ι s) :
    PolynomialSet κ ((fun x i => MvPolynomial.eval x (q i)) ⁻¹' s) := by
  induction hs with
  | positive p =>
      have h := PolynomialSet.positive (MvPolynomial.eval₂ MvPolynomial.C q p)
      convert h using 1
      ext x
      simp only [mem_preimage, mem_ofPred_eq, MvPolynomial.eval_eval₂]
      have hc : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℝ := by
        ext r
        simp
      rw [hc, MvPolynomial.eval₂_id]
  | compl hs ih => exact ih.compl
  | inter hs ht ihs iht => exact ihs.inter iht
  | union hs ht ihs iht => exact ihs.union iht

lemma coordinate_preimage (f : ι → κ) {s : Set (ι → ℝ)}
    (hs : PolynomialSet ι s) : PolynomialSet κ ((fun x i => x (f i)) ⁻¹' s) := by
  simpa only [MvPolynomial.eval_X] using preimage (fun i => MvPolynomial.X (f i)) hs

/-- Every scalar affine function on a finite coordinate space is a polynomial. -/
lemma affine_polynomial {n : ℕ} (f : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    ∃ p : MvPolynomial (Fin n) ℝ, ∀ x, MvPolynomial.eval x p = f x := by
  classical
  refine ⟨∑ i, MvPolynomial.C (f.linear (Pi.single i 1)) * MvPolynomial.X i +
    MvPolynomial.C (f 0), ?_⟩
  intro x
  simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [show f x = f.linear x + f 0 from congrFun f.decomp x]
  apply congrArg (fun z : ℝ => z + f 0)
  calc
    _ = f.linear (∑ i, x i • Pi.single i (1 : ℝ)) := by
      simp [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = f.linear x := by
      congr 1
      ext i
      simp [Pi.single_apply, mul_ite]

end PolynomialSets
end Submission.Obl.hs304_simplex_dual_semialgebraic_image
