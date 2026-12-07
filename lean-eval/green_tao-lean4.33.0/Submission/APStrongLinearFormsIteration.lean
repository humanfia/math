import Submission.APStrongLinearFormsStep

namespace Submission.APStrongLinearFormsIteration

noncomputable section

open Submission.Pseudorandom
open Submission.APLinearFormsBudget
open Submission.APStrongLinearFormsStep

lemma repeatedSquaringCoefficient (rounds : ℕ) :
    (((2 : ℝ) ^ (2 ^ rounds - 1)) ^ 2) * 2 =
      (2 : ℝ) ^ (2 ^ (rounds + 1) - 1) := by
  have hPositive : 0 < 2 ^ rounds := Nat.two_pow_pos rounds
  rw [← pow_mul]
  calc
    (2 : ℝ) ^ ((2 ^ rounds - 1) * 2) * 2 =
        (2 : ℝ) ^ ((2 ^ rounds - 1) * 2) * (2 : ℝ) ^ 1 := by norm_num
    _ = (2 : ℝ) ^ ((2 ^ rounds - 1) * 2 + 1) := (pow_add _ _ _).symm
    _ = (2 : ℝ) ^ (2 ^ (rounds + 1) - 1) := by
      congr 1
      rw [pow_succ]
      omega

theorem partialStrongAverage_empty_pow_le
    {length modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error : ℝ} (hError : error ≤ 1) {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (central : Fin length) (duplicated : Finset (Fin length))
    (hDuplicated : duplicated ⊆ (Finset.univ : Finset (Fin length)).erase central)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool)
    (hMajorant : ∀ value, 0 ≤ majorant value)
    (hFunctions : ∀ copy coordinate value,
      |functions copy coordinate value| ≤
        if useMajorant copy coordinate then majorant value else 1) :
    letI : NeZero modulus := ⟨(Fact.out : modulus.Prime).ne_zero⟩
    partialStrongAverage central ∅ functions useMajorant majorant ^ (2 ^ duplicated.card) ≤
      (2 : ℝ) ^ (2 ^ duplicated.card - 1) *
        partialStrongAverage central duplicated functions useMajorant majorant := by
  classical
  letI : NeZero modulus := ⟨(Fact.out : modulus.Prime).ne_zero⟩
  revert hDuplicated
  refine Finset.induction_on duplicated ?_ ?_
  · intro hSubset
    simp
  · intro next current hNext induction hSubset
    have hNextMember : next ∈ (Finset.univ : Finset (Fin length)).erase central :=
      hSubset (Finset.mem_insert_self next current)
    have hNextCentral : next ≠ central := (Finset.mem_erase.mp hNextMember).1
    have hCurrentSubset : current ⊆ (Finset.univ : Finset (Fin length)).erase central := by
      intro index hIndex
      exact hSubset (Finset.mem_insert_of_mem hIndex)
    by_cases hCurrentEmpty : current = ∅
    · subst current
      simpa using partialStrongAverage_sq_le_two_mul_insert hLength hLengthModulus
        hError hLinearForms central next ∅ hNextCentral (by simp)
        functions useMajorant hMajorant hFunctions
    · have hInduction := induction hCurrentSubset
      have hCardPositive : 0 < current.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hCurrentEmpty)
      have hEven : Even (2 ^ current.card) :=
        Nat.even_pow.mpr ⟨even_two, by omega⟩
      have hLeftNonnegative :
          0 ≤ partialStrongAverage central ∅ functions useMajorant majorant ^
            (2 ^ current.card) :=
        hEven.pow_nonneg _
      have hRightNonnegative :
          0 ≤ (2 : ℝ) ^ (2 ^ current.card - 1) *
            partialStrongAverage central current functions useMajorant majorant :=
        hLeftNonnegative.trans hInduction
      have hSquared :
          (partialStrongAverage central ∅ functions useMajorant majorant ^
              (2 ^ current.card)) ^ 2 ≤
            ((2 : ℝ) ^ (2 ^ current.card - 1) *
              partialStrongAverage central current functions useMajorant majorant) ^ 2 :=
        (sq_le_sq₀ hLeftNonnegative hRightNonnegative).2 hInduction
      have hTransition := partialStrongAverage_sq_le_two_mul_insert
        hLength hLengthModulus hError hLinearForms central next current hNextCentral hNext
        functions useMajorant hMajorant hFunctions
      have hExponent :
          2 ^ (insert next current).card = (2 ^ current.card) * 2 := by
        rw [Finset.card_insert_of_notMem hNext, pow_succ]
      calc
        partialStrongAverage central ∅ functions useMajorant majorant ^
            (2 ^ (insert next current).card) =
            (partialStrongAverage central ∅ functions useMajorant majorant ^
              (2 ^ current.card)) ^ 2 := by
          rw [hExponent, pow_mul]
        _ ≤ ((2 : ℝ) ^ (2 ^ current.card - 1) *
              partialStrongAverage central current functions useMajorant majorant) ^ 2 :=
          hSquared
        _ = ((2 : ℝ) ^ (2 ^ current.card - 1)) ^ 2 *
              partialStrongAverage central current functions useMajorant majorant ^ 2 := by
          ring
        _ ≤ ((2 : ℝ) ^ (2 ^ current.card - 1)) ^ 2 *
              (2 * partialStrongAverage central (insert next current) functions
                useMajorant majorant) :=
          mul_le_mul_of_nonneg_left hTransition (sq_nonneg _)
        _ = ((((2 : ℝ) ^ (2 ^ current.card - 1)) ^ 2) * 2) *
              partialStrongAverage central (insert next current) functions
                useMajorant majorant := by
          ring
        _ = (2 : ℝ) ^ (2 ^ (current.card + 1) - 1) *
              partialStrongAverage central (insert next current) functions
                useMajorant majorant := by
          rw [repeatedSquaringCoefficient]
        _ = (2 : ℝ) ^ (2 ^ (insert next current).card - 1) *
              partialStrongAverage central (insert next current) functions
                useMajorant majorant := by
          rw [Finset.card_insert_of_notMem hNext]

end

end Submission.APStrongLinearFormsIteration
