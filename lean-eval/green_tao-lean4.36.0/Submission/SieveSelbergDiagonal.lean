import Submission.SieveIndependentMain

open scoped BigOperators

namespace Submission.SieveSelbergDiagonal

open Finset
open Submission.SieveExpansion
open Submission.SieveIndependentMain

noncomputable def wCoprimeSquarefreeDivisorSupport
    (level wModulus : ℕ) : Finset ℕ := by
  classical
  exact (divisorSupport level).filter fun divisor =>
    Squarefree divisor ∧ wModulus.Coprime divisor

lemma mem_wCoprimeSquarefreeDivisorSupport
    {level wModulus divisor : ℕ} :
    divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus ↔
      divisor ∈ divisorSupport level ∧ Squarefree divisor ∧
        wModulus.Coprime divisor := by
  simp [wCoprimeSquarefreeDivisorSupport]

theorem wCoprimeSquarefreeDivisorPairSupport_eq_product
    (level wModulus : ℕ) :
    wCoprimeSquarefreeDivisorPairSupport level wModulus =
      wCoprimeSquarefreeDivisorSupport level wModulus ×ˢ
        wCoprimeSquarefreeDivisorSupport level wModulus := by
  classical
  ext pair
  rcases pair with ⟨left, right⟩
  simp [mem_wCoprimeSquarefreeDivisorPairSupport,
    mem_squarefreeDivisorPairSupport, divisorPairSupport, PairSquarefree,
    PairWCoprime, mem_wCoprimeSquarefreeDivisorSupport]
  aesop

lemma one_div_lcm_cast_eq_gcd_div_mul
    {left right : ℕ} (hLeft : 0 < left) (hRight : 0 < right) :
    (1 : ℝ) / (left.lcm right : ℝ) =
      (left.gcd right : ℝ) / ((left : ℝ) * right) := by
  have hLeftReal : (left : ℝ) ≠ 0 := by positivity
  have hRightReal : (right : ℝ) ≠ 0 := by positivity
  have hLcm : left.lcm right ≠ 0 := Nat.lcm_ne_zero hLeft.ne' hRight.ne'
  have hLcmReal : (left.lcm right : ℝ) ≠ 0 := by exact_mod_cast hLcm
  field_simp
  exact_mod_cast (Nat.gcd_mul_lcm left right).symm.trans (mul_comm _ _)

lemma sum_totient_common_divisors
    {level left right : ℕ}
    (hLeft : left ∈ divisorSupport level) :
    (∑ divisor ∈ divisorSupport level,
        if ((divisor ∣ left) ∧ (divisor ∣ right)) then
          (Nat.totient divisor : ℝ) else 0) =
      (left.gcd right : ℝ) := by
  have hLeftData := mem_divisorSupport.mp hLeft
  have hGcdPositive : 0 < left.gcd right :=
    Nat.gcd_pos_of_pos_left right hLeftData.1
  have hFilter :
      (divisorSupport level).filter (fun divisor =>
        (divisor ∣ left) ∧ (divisor ∣ right)) = (left.gcd right).divisors := by
    ext divisor
    rw [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hDivisorLeft, hDivisorRight⟩
      exact ⟨Nat.dvd_gcd hDivisorLeft hDivisorRight, hGcdPositive.ne'⟩
    · rintro ⟨hDivisorGcd, _⟩
      obtain ⟨hDivisorLeft, hDivisorRight⟩ := Nat.dvd_gcd_iff.mp hDivisorGcd
      have hDivisorPositive := Nat.pos_of_dvd_of_pos hDivisorLeft hLeftData.1
      have hDivisorLevel : divisor ≤ level :=
        (Nat.le_of_dvd hLeftData.1 hDivisorLeft).trans hLeftData.2
      exact ⟨mem_divisorSupport.mpr ⟨hDivisorPositive, hDivisorLevel⟩,
        hDivisorLeft, hDivisorRight⟩
  rw [← sum_filter, hFilter]
  exact_mod_cast Nat.sum_totient (left.gcd right)

noncomputable def divisorTransform (support : Finset ℕ)
    (coefficient : ℕ → ℝ) (divisor : ℕ) : ℝ :=
  ∑ value ∈ support, if divisor ∣ value then coefficient value / value else 0

lemma pairKernel_eq_totient_sum
    {level left right : ℕ}
    (hLeft : left ∈ divisorSupport level)
    (hRight : right ∈ divisorSupport level)
    (coefficient : ℕ → ℝ) :
    coefficient left * coefficient right * (1 / (left.lcm right : ℝ)) =
      ∑ divisor ∈ divisorSupport level,
        (Nat.totient divisor : ℝ) *
          ((if divisor ∣ left then coefficient left / left else 0) *
            (if divisor ∣ right then coefficient right / right else 0)) := by
  have hLeftPositive := (mem_divisorSupport.mp hLeft).1
  have hRightPositive := (mem_divisorSupport.mp hRight).1
  have hLeftReal : (left : ℝ) ≠ 0 := by positivity
  have hRightReal : (right : ℝ) ≠ 0 := by positivity
  rw [one_div_lcm_cast_eq_gcd_div_mul hLeftPositive hRightPositive]
  calc
    coefficient left * coefficient right *
          ((left.gcd right : ℝ) / ((left : ℝ) * right)) =
        (left.gcd right : ℝ) *
          ((coefficient left / left) * (coefficient right / right)) := by
      field_simp
    _ = (∑ divisor ∈ divisorSupport level,
          if ((divisor ∣ left) ∧ (divisor ∣ right)) then
            (Nat.totient divisor : ℝ) else 0) *
          ((coefficient left / left) * (coefficient right / right)) := by
      rw [sum_totient_common_divisors hLeft]
    _ = ∑ divisor ∈ divisorSupport level,
        (Nat.totient divisor : ℝ) *
          ((if divisor ∣ left then coefficient left / left else 0) *
            (if divisor ∣ right then coefficient right / right else 0)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro divisor hDivisor
      by_cases hDivisorLeft : divisor ∣ left <;>
        by_cases hDivisorRight : divisor ∣ right <;>
        simp [hDivisorLeft, hDivisorRight]

theorem lcmQuadraticForm_eq_totientDiagonal
    (level : ℕ) (support : Finset ℕ) (coefficient : ℕ → ℝ)
    (hSupport : ∀ divisor ∈ support, divisor ∈ divisorSupport level) :
    (∑ left ∈ support, ∑ right ∈ support,
        coefficient left * coefficient right * (1 / (left.lcm right : ℝ))) =
      ∑ divisor ∈ divisorSupport level,
        (Nat.totient divisor : ℝ) *
          divisorTransform support coefficient divisor ^ 2 := by
  calc
    (∑ left ∈ support, ∑ right ∈ support,
        coefficient left * coefficient right * (1 / (left.lcm right : ℝ))) =
        ∑ left ∈ support, ∑ right ∈ support,
          ∑ divisor ∈ divisorSupport level,
            (Nat.totient divisor : ℝ) *
              ((if divisor ∣ left then coefficient left / left else 0) *
                (if divisor ∣ right then coefficient right / right else 0)) := by
      apply Finset.sum_congr rfl
      intro left hLeft
      apply Finset.sum_congr rfl
      intro right hRight
      exact pairKernel_eq_totient_sum (hSupport left hLeft)
        (hSupport right hRight) coefficient
    _ = ∑ left ∈ support, ∑ divisor ∈ divisorSupport level,
          ∑ right ∈ support,
            (Nat.totient divisor : ℝ) *
              ((if divisor ∣ left then coefficient left / left else 0) *
                (if divisor ∣ right then coefficient right / right else 0)) := by
      apply Finset.sum_congr rfl
      intro left hLeft
      rw [Finset.sum_comm]
    _ = ∑ divisor ∈ divisorSupport level, ∑ left ∈ support,
          ∑ right ∈ support,
            (Nat.totient divisor : ℝ) *
              ((if divisor ∣ left then coefficient left / left else 0) *
                (if divisor ∣ right then coefficient right / right else 0)) := by
      rw [Finset.sum_comm]
    _ = ∑ divisor ∈ divisorSupport level,
        (Nat.totient divisor : ℝ) *
          divisorTransform support coefficient divisor ^ 2 := by
      apply Finset.sum_congr rfl
      intro divisor hDivisor
      unfold divisorTransform
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro left hLeft
      rw [Finset.mul_sum]

noncomputable def oneFormSelbergTransform
    (level wModulus divisor : ℕ) : ℝ :=
  divisorTransform (wCoprimeSquarefreeDivisorSupport level wModulus)
    (sieveCoefficient level) divisor

theorem oneFormSelbergFactor_eq_totientDiagonal (level wModulus : ℕ) :
    oneFormSelbergFactor level wModulus =
      ∑ divisor ∈ divisorSupport level,
        (Nat.totient divisor : ℝ) *
          oneFormSelbergTransform level wModulus divisor ^ 2 := by
  rw [oneFormSelbergFactor_eq_wCoprime_sum,
    wCoprimeSquarefreeDivisorPairSupport_eq_product, Finset.sum_product]
  change (∑ left ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
      ∑ right ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
        sieveCoefficient level left * sieveCoefficient level right *
          (1 / (left.lcm right : ℝ))) = _
  rw [lcmQuadraticForm_eq_totientDiagonal]
  · rfl
  · intro divisor hDivisor
    exact (mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor).1

theorem oneFormSelbergFactor_nonnegative (level wModulus : ℕ) :
    0 ≤ oneFormSelbergFactor level wModulus := by
  rw [oneFormSelbergFactor_eq_totientDiagonal]
  positivity

lemma oneFormSelbergFactor_zero (wModulus : ℕ) :
    oneFormSelbergFactor 0 wModulus = 0 := by
  rw [oneFormSelbergFactor_eq_totientDiagonal]
  simp [divisorSupport]

lemma oneFormSelbergFactor_one (wModulus : ℕ) :
    oneFormSelbergFactor 1 wModulus = 0 := by
  have hSupport : squarefreeDivisorPairSupport 1 = {(1, 1)} := by
    ext pair
    rcases pair with ⟨left, right⟩
    simp [mem_squarefreeDivisorPairSupport, divisorPairSupport, divisorSupport,
      PairSquarefree]
    rintro rfl rfl
    exact ⟨squarefree_one, squarefree_one⟩
  rw [oneFormSelbergFactor, hSupport]
  simp [divisorPairCoefficient, sieveCoefficient]

end Submission.SieveSelbergDiagonal
