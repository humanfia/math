import Submission.Helpers

open LeanEval.Combinatorics.AlternatingSignMatrix
open Matrix
open scoped BigOperators

namespace Submission.Helpers

lemma firstStage_exists_one {n : ℕ} (C : InterlacingPattern (n + 1)) :
    ∃ k : Fin (n + 1), C.1 1 k = 1 := by
  by_contra h
  push Not at h
  have hzero : ∀ k : Fin (n + 1), C.1 1 k = 0 := by
    intro k
    exact (C.property.1 1 k).resolve_right (h k)
  have hsum := firstStage_sum C
  simp only [hzero, Finset.sum_const_zero] at hsum
  norm_num at hsum

noncomputable def firstStagePosition {n : ℕ} (C : InterlacingPattern (n + 1)) : Fin (n + 1) :=
  Classical.choose (firstStage_exists_one C)

lemma firstStagePosition_spec {n : ℕ} (C : InterlacingPattern (n + 1)) :
    C.1 1 (firstStagePosition C) = 1 :=
  Classical.choose_spec (firstStage_exists_one C)

lemma firstStage_one_unique {n : ℕ} (C : InterlacingPattern (n + 1))
    {k j : Fin (n + 1)} (hk : C.1 1 k = 1) (hj : C.1 1 j = 1) : j = k := by
  by_contra hjk
  have hzero := firstStage_eq_zero_of_ne C hk hjk
  omega

noncomputable def topRefinedSigmaEquiv (n : ℕ) :
    InterlacingPattern (n + 1) ≃ (Σ k : Fin (n + 1), TopRefinedPattern n k) where
  toFun C := ⟨firstStagePosition C, C, firstStagePosition_spec C⟩
  invFun C := C.2.1
  left_inv C := rfl
  right_inv C := by
    rcases C with ⟨k, C⟩
    have hk : firstStagePosition C.1 = k :=
      firstStage_one_unique C.1 C.property (firstStagePosition_spec C.1)
    have hp : ∀ X : InterlacingPattern (n + 1),
        (X.1 1 (firstStagePosition C.1) = 1) ↔ (X.1 1 k = 1) := by
      intro X
      rw [hk]
    exact Sigma.ext hk ((Subtype.heq_iff_coe_eq hp).2 rfl)

lemma interlacingCount_succ_eq_sum_topRefinedCount (n : ℕ) :
    interlacingCount (n + 1) = ∑ k : Fin (n + 1), topRefinedCount n k := by
  rw [show interlacingCount (n + 1) =
      Fintype.card (Σ k : Fin (n + 1), TopRefinedPattern n k) by
    exact Fintype.card_congr (topRefinedSigmaEquiv n)]
  exact Fintype.card_sigma

lemma ring_multichoose_nat_succ (a k : ℕ) :
    Ring.multichoose ((a + 1 : ℕ) : ℚ) k = (Nat.choose (a + k) k : ℚ) := by
  rw [Ring.multichoose_eq]
  rw [show ((a + 1 : ℕ) : ℚ) + k - 1 = ((a + k : ℕ) : ℚ) by
    push_cast
    ring]
  exact Ring.choose_natCast (R := ℚ) (a + k) k

lemma multichoose_convolution_q (a n : ℕ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        Ring.multichoose ((a + 1 : ℕ) : ℚ) ij.1 *
          Ring.multichoose ((a + 1 : ℕ) : ℚ) ij.2) =
      Ring.multichoose ((2 * a + 2 : ℕ) : ℚ) n := by
  let u : ℤˣ := Int.negOnePow (n : ℤ)
  apply smul_left_cancel u
  rw [Finset.smul_sum]
  have h := Ring.add_choose_eq (R := ℚ)
    (r := -((a + 1 : ℕ) : ℚ)) (s := -((a + 1 : ℕ) : ℚ)) n (Commute.refl _)
  rw [show -((a + 1 : ℕ) : ℚ) + -((a + 1 : ℕ) : ℚ) =
      -((2 * a + 2 : ℕ) : ℚ) by
    push_cast
    ring] at h
  rw [Ring.choose_neg'] at h
  change (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      Int.negOnePow (n : ℤ) •
        (Ring.multichoose ((a + 1 : ℕ) : ℚ) x.1 *
          Ring.multichoose ((a + 1 : ℕ) : ℚ) x.2)) =
    Int.negOnePow (n : ℤ) • Ring.multichoose ((2 * a + 2 : ℕ) : ℚ) n
  rw [h]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [Ring.choose_neg', Ring.choose_neg']
  change Int.negOnePow (n : ℤ) •
      (Ring.multichoose ((a + 1 : ℕ) : ℚ) ij.1 *
        Ring.multichoose ((a + 1 : ℕ) : ℚ) ij.2) =
    (Int.negOnePow (ij.1 : ℤ) • Ring.multichoose ((a + 1 : ℕ) : ℚ) ij.1) *
      (Int.negOnePow (ij.2 : ℤ) • Ring.multichoose ((a + 1 : ℕ) : ℚ) ij.2)
  rw [smul_mul_smul_comm]
  congr 1
  rw [← Int.negOnePow_add]
  congr 1
  exact_mod_cast (Finset.HasAntidiagonal.mem_antidiagonal.mp hij).symm

lemma shifted_choose_convolution_q (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (Nat.choose (n + k) n : ℚ) * (Nat.choose (2 * n - k) n : ℚ)) =
      (Nat.choose (3 * n + 1) n : ℚ) := by
  calc
    (∑ k ∈ Finset.range (n + 1),
        (Nat.choose (n + k) n : ℚ) * (Nat.choose (2 * n - k) n : ℚ)) =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose (n + k) n : ℚ) * (Nat.choose (n + (n - k)) n : ℚ) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n := by simpa using hk
      congr 3
      omega
    _ = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          (Nat.choose (n + ij.1) n : ℚ) * (Nat.choose (n + ij.2) n : ℚ) :=
      (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k j => (Nat.choose (n + k) n : ℚ) * (Nat.choose (n + j) n : ℚ)) n).symm
    _ = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          Ring.multichoose ((n + 1 : ℕ) : ℚ) ij.1 *
            Ring.multichoose ((n + 1 : ℕ) : ℚ) ij.2 := by
      apply Finset.sum_congr rfl
      intro ij hij
      rw [ring_multichoose_nat_succ, ring_multichoose_nat_succ]
      rw [Nat.choose_symm_add, Nat.choose_symm_add]
    _ = Ring.multichoose ((2 * n + 2 : ℕ) : ℚ) n :=
      multichoose_convolution_q n n
    _ = (Nat.choose (3 * n + 1) n : ℚ) := by
      rw [ring_multichoose_nat_succ]
      congr 2
      omega

def RefinedInterlacingFormula : Prop :=
  ∀ (n : ℕ) (k : Fin (n + 1)),
    topRefinedCount n k * Nat.choose (2 * n) n =
      interlacingCount n * Nat.choose (n + k.1) n * Nat.choose (2 * n - k.1) n

lemma choose_recurrence_of_refined_formula (href : RefinedInterlacingFormula) (n : ℕ) :
    interlacingCount (n + 1) * Nat.choose (2 * n) n =
      interlacingCount n * Nat.choose (3 * n + 1) n := by
  rw [interlacingCount_succ_eq_sum_topRefinedCount, Finset.sum_mul]
  calc
    (∑ k : Fin (n + 1), topRefinedCount n k * Nat.choose (2 * n) n) =
        ∑ k : Fin (n + 1),
          interlacingCount n * Nat.choose (n + k.1) n * Nat.choose (2 * n - k.1) n := by
      apply Finset.sum_congr rfl
      intro k hk
      exact href n k
    _ = interlacingCount n * ∑ k : Fin (n + 1),
          Nat.choose (n + k.1) n * Nat.choose (2 * n - k.1) n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = interlacingCount n * ∑ k ∈ Finset.range (n + 1),
          Nat.choose (n + k) n * Nat.choose (2 * n - k) n := by
      congr 1
      simpa using (Fin.sum_univ_eq_sum_range
        (fun k => Nat.choose (n + k) n * Nat.choose (2 * n - k) n) (n + 1))
    _ = interlacingCount n * Nat.choose (3 * n + 1) n := by
      congr 1
      exact_mod_cast shifted_choose_convolution_q n

lemma recurrence_of_refined_formula (href : RefinedInterlacingFormula) :
    InterlacingCountRecurrence := by
  intro n
  have hchoose := choose_recurrence_of_refined_formula href n
  have hmiddle : Nat.choose (2 * n) n * Nat.factorial n * Nat.factorial n =
      Nat.factorial (2 * n) := by
    simpa [show 2 * n - n = n by omega] using
      Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  have hlarge : Nat.choose (3 * n + 1) n * Nat.factorial n *
      Nat.factorial (2 * n + 1) = Nat.factorial (3 * n + 1) := by
    simpa [show 3 * n + 1 - n = 2 * n + 1 by omega] using
      Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n + 1 by omega)
  calc
    interlacingCount (n + 1) * Nat.factorial (2 * n + 1) * Nat.factorial (2 * n) =
        interlacingCount (n + 1) * Nat.factorial (2 * n + 1) *
          (Nat.choose (2 * n) n * Nat.factorial n * Nat.factorial n) := by rw [hmiddle]
    _ = (interlacingCount (n + 1) * Nat.choose (2 * n) n) *
          Nat.factorial n * Nat.factorial n * Nat.factorial (2 * n + 1) := by ring
    _ = (interlacingCount n * Nat.choose (3 * n + 1) n) *
          Nat.factorial n * Nat.factorial n * Nat.factorial (2 * n + 1) := by rw [hchoose]
    _ = interlacingCount n *
          (Nat.choose (3 * n + 1) n * Nat.factorial n * Nat.factorial (2 * n + 1)) *
          Nat.factorial n := by ring
    _ = interlacingCount n * Nat.factorial (3 * n + 1) * Nat.factorial n := by rw [hlarge]

def RefinedAdjacentRecurrence : Prop :=
  ∀ (n : ℕ) (k : Fin n),
    (k.1 + 1) * (2 * n - k.1) * topRefinedCount n k.succ =
      (n + k.1 + 1) * (n - k.1) * topRefinedCount n k.castSucc

lemma refinedChooseWeight_adjacent (n : ℕ) (k : Fin n) :
    (k.1 + 1) * (2 * n - k.1) *
        (Nat.choose (n + k.1 + 1) n * Nat.choose (2 * n - (k.1 + 1)) n) =
      (n + k.1 + 1) * (n - k.1) *
        (Nat.choose (n + k.1) n * Nat.choose (2 * n - k.1) n) := by
  have hk : k.1 < n := k.2
  have hleft : Nat.choose (n + k.1) n * (n + k.1 + 1) =
      Nat.choose (n + k.1 + 1) n * (k.1 + 1) := by
    simpa [show n + k.1 + 1 - n = k.1 + 1 by omega] using
      Nat.choose_mul_succ_eq (n + k.1) n
  have hright : Nat.choose (2 * n - (k.1 + 1)) n * (2 * n - k.1) =
      Nat.choose (2 * n - k.1) n * (n - k.1) := by
    have h := Nat.choose_mul_succ_eq (2 * n - k.1 - 1) n
    have hsub : 2 * n - (k.1 + 1) = 2 * n - k.1 - 1 := by omega
    rw [hsub]
    simpa [show 2 * n - k.1 - 1 + 1 = 2 * n - k.1 by omega,
      show 2 * n - k.1 - n = n - k.1 by omega] using h
  calc
    (k.1 + 1) * (2 * n - k.1) *
        (Nat.choose (n + k.1 + 1) n * Nat.choose (2 * n - (k.1 + 1)) n) =
      (Nat.choose (n + k.1 + 1) n * (k.1 + 1)) *
        (Nat.choose (2 * n - (k.1 + 1)) n * (2 * n - k.1)) := by ring
    _ = (Nat.choose (n + k.1) n * (n + k.1 + 1)) *
        (Nat.choose (2 * n - k.1) n * (n - k.1)) := by rw [hleft, hright]
    _ = (n + k.1 + 1) * (n - k.1) *
        (Nat.choose (n + k.1) n * Nat.choose (2 * n - k.1) n) := by ring

lemma refined_formula_of_adjacent_recurrence (hrec : RefinedAdjacentRecurrence) :
    RefinedInterlacingFormula := by
  intro n k
  induction k using Fin.induction with
  | zero =>
      rw [topRefinedCount_zero_eq_interlacingCount]
      simp
  | succ k ih =>
      have hk : k.1 < n := k.2
      have hpos : 0 < (k.1 + 1) * (2 * n - k.1) := by
        apply Nat.mul_pos
        · omega
        · omega
      apply Nat.eq_of_mul_eq_mul_left hpos
      calc
        (k.1 + 1) * (2 * n - k.1) *
            (topRefinedCount n k.succ * Nat.choose (2 * n) n) =
          ((k.1 + 1) * (2 * n - k.1) * topRefinedCount n k.succ) *
            Nat.choose (2 * n) n := by ring
        _ = ((n + k.1 + 1) * (n - k.1) * topRefinedCount n k.castSucc) *
            Nat.choose (2 * n) n := by rw [hrec n k]
        _ = (n + k.1 + 1) * (n - k.1) *
            (topRefinedCount n k.castSucc * Nat.choose (2 * n) n) := by ring
        _ = (n + k.1 + 1) * (n - k.1) *
            (interlacingCount n * Nat.choose (n + k.1) n *
              Nat.choose (2 * n - k.1) n) := by
          simpa using (congrArg (fun x => (n + k.1 + 1) * (n - k.1) * x) ih)
        _ = interlacingCount n * ((n + k.1 + 1) * (n - k.1) *
            (Nat.choose (n + k.1) n * Nat.choose (2 * n - k.1) n)) := by ring
        _ = interlacingCount n * ((k.1 + 1) * (2 * n - k.1) *
            (Nat.choose (n + k.1 + 1) n *
              Nat.choose (2 * n - (k.1 + 1)) n)) := by
          rw [refinedChooseWeight_adjacent n k]
        _ = (k.1 + 1) * (2 * n - k.1) *
            (interlacingCount n * Nat.choose (n + k.1 + 1) n *
              Nat.choose (2 * n - (k.1 + 1)) n) := by ring

end Submission.Helpers
