import Submission.ChenTheorem.DyadicInterval.ChenWeight

set_option autoImplicit false

open Finset
open scoped Classical

namespace Chen.DyadicInterval

/-!
# Symmetrizing the last two factors of Chen's triple

Dropping the order condition on the last two primes produces a genuinely
separable bilinear sequence.  The unordered multiplicity is twice the
ordered multiplicity apart from the diagonal where the last two primes
coincide.  This file proves that finite identity exactly.
-/

/-- Prime triples with the same ranges as `orderedTriples`, but without an
order imposed on the last two factors. -/
noncomputable def unorderedTriples (x m : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (((range (m + 1)) ×ˢ range (m + 1)) ×ˢ range (m + 1)).filter fun q =>
    q.1.1.Prime ∧ q.1.2.Prime ∧ q.2.Prime ∧
      (x : ℝ) ^ ((1 : ℝ) / 8) < q.1.1 ∧
      (q.1.1 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3) ∧
      (x : ℝ) ^ ((1 : ℝ) / 3) < q.1.2 ∧
      (x : ℝ) ^ ((1 : ℝ) / 3) < q.2 ∧
      m = q.1.1 * q.1.2 * q.2

/-- Multiplicity of the unordered representation. -/
noncomputable def unorderedTripleMultiplicity (x m : ℕ) : ℕ :=
  (unorderedTriples x m).card

/-- The diagonal part, where the last two represented primes agree. -/
noncomputable def diagonalTriples (x m : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (unorderedTriples x m).filter fun q => q.1.2 = q.2

/-- Multiplicity of the diagonal representation. -/
noncomputable def diagonalTripleMultiplicity (x m : ℕ) : ℕ :=
  (diagonalTriples x m).card

private def swapLastFactors (q : (ℕ × ℕ) × ℕ) : (ℕ × ℕ) × ℕ :=
  ((q.1.1, q.2), q.1.2)

private theorem swapLastFactors_involutive (q : (ℕ × ℕ) × ℕ) :
    swapLastFactors (swapLastFactors q) = q := by
  rcases q with ⟨⟨a, b⟩, c⟩
  rfl

private theorem swapLastFactors_mem_unordered_iff
    {x m : ℕ} {q : (ℕ × ℕ) × ℕ} :
    swapLastFactors q ∈ unorderedTriples x m ↔
      q ∈ unorderedTriples x m := by
  rcases q with ⟨⟨a, b⟩, c⟩
  simp [swapLastFactors, unorderedTriples, mul_right_comm,
    and_left_comm, and_comm, and_assoc]

private theorem orderedTriples_eq_unordered_filter (x m : ℕ) :
    orderedTriples x m =
      (unorderedTriples x m).filter fun q => q.1.2 ≤ q.2 := by
  ext q
  rcases q with ⟨⟨a, b⟩, c⟩
  simp only [orderedTriples, unorderedTriples, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range]
  have hmono (hb : (x : ℝ) ^ ((1 : ℝ) / 3) < (b : ℝ))
      (hbc : b ≤ c) :
      (x : ℝ) ^ ((1 : ℝ) / 3) < (c : ℝ) :=
    hb.trans_le (by exact_mod_cast hbc)
  aesop

private theorem descending_card_eq_ascending_card (x m : ℕ) :
    ((unorderedTriples x m).filter fun q => q.2 < q.1.2).card =
      ((unorderedTriples x m).filter fun q => q.1.2 < q.2).card := by
  apply Finset.card_bij (fun q _ => swapLastFactors q)
  · intro q hq
    have hqData := Finset.mem_filter.mp hq
    apply Finset.mem_filter.mpr
    exact ⟨(swapLastFactors_mem_unordered_iff).2 hqData.1, hqData.2⟩
  · intro q hq r hr hqr
    have := congrArg swapLastFactors hqr
    simpa only [swapLastFactors_involutive] using this
  · intro q hq
    refine ⟨swapLastFactors q, ?_, ?_⟩
    · have hqData := Finset.mem_filter.mp hq
      apply Finset.mem_filter.mpr
      exact ⟨(swapLastFactors_mem_unordered_iff).2 hqData.1, hqData.2⟩
    · exact swapLastFactors_involutive q

/-- Exact symmetrization identity
`unordered + diagonal = 2 * ordered`. -/
theorem unordered_add_diagonal_eq_two_mul_ordered (x m : ℕ) :
    unorderedTripleMultiplicity x m + diagonalTripleMultiplicity x m =
      2 * tripleMultiplicity x m := by
  let U := unorderedTriples x m
  let O := U.filter fun q => q.1.2 ≤ q.2
  let D := U.filter fun q => q.1.2 = q.2
  let A := U.filter fun q => q.1.2 < q.2
  let B := U.filter fun q => q.2 < q.1.2
  have hU : U.card = O.card + B.card := by
    have hsplit := U.card_filter_add_card_filter_not
      (fun q => q.1.2 ≤ q.2)
    simpa only [O, B, not_le] using hsplit.symm
  have hO : O.card = A.card + D.card := by
    have hsplit := O.card_filter_add_card_filter_not
      (fun q => q.1.2 < q.2)
    have hOA : O.filter (fun q => q.1.2 < q.2) = A := by
      ext q
      simp only [Finset.mem_filter, O, A]
      constructor
      · rintro ⟨⟨hq, _hle⟩, hlt⟩
        exact ⟨hq, hlt⟩
      · rintro ⟨hq, hlt⟩
        exact ⟨⟨hq, hlt.le⟩, hlt⟩
    have hOD : O.filter (fun q => ¬q.1.2 < q.2) = D := by
      ext q
      simp only [Finset.mem_filter, O, D]
      constructor
      · rintro ⟨⟨hq, hle⟩, hnlt⟩
        exact ⟨hq, Nat.le_antisymm hle (Nat.le_of_not_gt hnlt)⟩
      · rintro ⟨hq, heq⟩
        exact ⟨⟨hq, heq.le⟩, not_lt_of_ge heq.ge⟩
    rw [hOA, hOD] at hsplit
    exact hsplit.symm
  have hAB : B.card = A.card := by
    simpa only [U, A, B] using descending_card_eq_ascending_card x m
  have hordered : O.card = tripleMultiplicity x m := by
    simpa only [O, U, tripleMultiplicity] using
      congrArg Finset.card (orderedTriples_eq_unordered_filter x m).symm
  have hdiag : D.card = diagonalTripleMultiplicity x m := by
    rfl
  have hcard : U.card + D.card = 2 * O.card := by omega
  simpa only [unorderedTripleMultiplicity, U, ← hdiag, ← hordered] using hcard

/-- Von-Mangoldt mass of the unordered triple sequence on the target
interval. -/
noncomputable def unorderedA₃ (x : ℕ) : ℝ :=
  ∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
    ArithmeticFunction.vonMangoldt n * unorderedTripleMultiplicity x (n + 2)

/-- Von-Mangoldt mass of the repeated-last-prime diagonal. -/
noncomputable def diagonalA₃ (x : ℕ) : ℝ :=
  ∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
    ArithmeticFunction.vonMangoldt n * diagonalTripleMultiplicity x (n + 2)

/-- The pointwise symmetrization identity after summing with the common
nonnegative von-Mangoldt weight. -/
theorem unorderedA₃_add_diagonalA₃_eq_two_mul_A₃ (x : ℕ) :
    unorderedA₃ x + diagonalA₃ x = 2 * A₃ x := by
  unfold unorderedA₃ diagonalA₃ A₃
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← mul_add]
  norm_cast
  rw [unordered_add_diagonal_eq_two_mul_ordered]
  push_cast
  ring

theorem A₃_le_unorderedA₃_div_two_add_diagonalA₃_div_two (x : ℕ) :
    A₃ x ≤ unorderedA₃ x / 2 + diagonalA₃ x / 2 := by
  have h := unorderedA₃_add_diagonalA₃_eq_two_mul_A₃ x
  linarith

end Chen.DyadicInterval
