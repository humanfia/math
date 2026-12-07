-- Adapted from: here:o012
import Mathlib

/-! Reordering crossings conjugates the signed Lee cube by the signs of the
induced permutations on active coordinates. -/

namespace Submission.Lib.LeeCubeSigns

open scoped Classical
noncomputable section

variable {I J : Type*} [LinearOrder I] [LinearOrder J]

private def beforeSign {X : Type*} [LinearOrder X] (i j : X) : ℚ := if i < j then -1 else 1

private def inversionFactor (e : I ≃ J) (i j : I) : ℚ :=
  if i < j ∧ e j < e i then -1 else 1

private def sortSign (e : I ≃ J) (A : Finset I) : ℚ :=
  ∏ i ∈ A, ∏ j ∈ A, inversionFactor e i j

private theorem sortSign_insert (e : I ≃ J) (A : Finset I) (j : I) (hj : j ∉ A) :
    sortSign e (insert j A) = sortSign e A *
      ∏ i ∈ A, (inversionFactor e j i * inversionFactor e i j) := by
  simp only [sortSign, Finset.prod_insert hj, Finset.prod_mul_distrib]
  rw [show inversionFactor e j j = 1 by simp [inversionFactor]]
  ring

private theorem inversion_before (e : I ≃ J) (i j : I) :
    inversionFactor e j i * inversionFactor e i j * beforeSign (e i) (e j) = beforeSign i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · rcases lt_or_gt_of_ne (e.injective.ne h.ne) with he | he <;>
      norm_num [inversionFactor, beforeSign, h, h.not_gt, he, he.not_gt]
  · simp [inversionFactor, beforeSign]
  · rcases lt_or_gt_of_ne (e.injective.ne h.ne.symm) with he | he <;>
      norm_num [inversionFactor, beforeSign, h, h.not_gt, he, he.not_gt]

private def active [Fintype I] (s : I → Bool) := Finset.univ.filter (fun i => s i = true)

/-- The sign of the permutation induced on the ordered set of one-resolutions. -/
def cubePermutationSign [Fintype I] (e : I ≃ J) (s : I → Bool) : ℚ := sortSign e (active s)

theorem cubePermutationSign_sq [Fintype I] (e : I ≃ J) (s : I → Bool) :
    cubePermutationSign e s * cubePermutationSign e s = 1 := by
  delta cubePermutationSign sortSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  delta inversionFactor
  split <;> norm_num

omit [LinearOrder I] in
private theorem before_prod (e : I ≃ J) [Fintype I] [Fintype J] (s : I → Bool) (j : I) :
    (∏ i ∈ active s, beforeSign (e i) (e j)) =
      (-1 : ℚ) ^ Nat.card {k : J // k < e j ∧ s (e.symm k) = true} := by
  have h := Nat.card_congr (e.subtypeEquiv
    (p := fun i => e i < e j ∧ s i = true)
    (q := fun k => k < e j ∧ s (e.symm k) = true) (fun i => by simp))
  rw [← h, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [beforeSign, Finset.prod_ite, active, Finset.filter_filter, and_comm]

/-- Reordering crossings conjugates the signed edge coefficients by the sign of the
induced permutation of the active coordinates. This applies to any cube bijection,
including a cyclic change of braid levels and commuting disjoint crossings. -/
theorem cube_sign_reindex [Fintype I] [Fintype J] (e : I ≃ J) (s t : I → Bool) (j : I)
    (hj : s j = false) (hj' : t j = true) (hoff : ∀ k ≠ j, s k = t k) :
    cubePermutationSign e t * (-1 : ℚ) ^ Nat.card {k : J // k < e j ∧ s (e.symm k) = true} =
      cubePermutationSign e s * (-1 : ℚ) ^ Nat.card {k : I // k < j ∧ s k = true} := by
  have ht : active t = insert j (active s) := by
    ext k
    by_cases hk : k = j
    · simp [active, hk, hj']
    · simp [active, hk, hoff k hk]
  have hn : j ∉ active s := by simp [active, hj]
  have hs : (∏ i ∈ active s, beforeSign i j) =
      (-1 : ℚ) ^ Nat.card {k : I // k < j ∧ s k = true} := before_prod (Equiv.refl I) s j
  rw [← before_prod e s j, ← hs]
  change sortSign e (active t) * _ = sortSign e (active s) * _
  rw [ht, sortSign_insert e _ _ hn, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [inversion_before]

end

end Submission.Lib.LeeCubeSigns
