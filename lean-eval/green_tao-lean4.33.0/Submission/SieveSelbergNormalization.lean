import Submission.SieveSelbergSupport

open scoped BigOperators

namespace Submission.SieveSelbergNormalization

open Finset
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveSelbergDiagonal
open Submission.SieveSelbergSupport

noncomputable def coprimeDivisorSupport (bound modulus : ℕ) : Finset ℕ := by
  classical
  exact (divisorSupport bound).filter fun divisor => modulus.Coprime divisor

lemma mem_coprimeDivisorSupport {bound modulus divisor : ℕ} :
    divisor ∈ coprimeDivisorSupport bound modulus ↔
      divisor ∈ divisorSupport bound ∧ modulus.Coprime divisor := by
  simp [coprimeDivisorSupport]

lemma selbergCofactorSupport_subset_coprimeDivisorSupport
    {level wModulus divisor : ℕ} :
    selbergCofactorSupport level wModulus divisor ⊆
      coprimeDivisorSupport (level / divisor) (wModulus * divisor) := by
  intro cofactor hCofactor
  have hData := mem_selbergCofactorSupport.mp hCofactor
  exact mem_coprimeDivisorSupport.mpr ⟨hData.1,
    Nat.coprime_mul_iff_left.mpr ⟨hData.2.2,
      Nat.coprime_of_squarefree_mul hData.2.1⟩⟩

lemma mem_selbergCofactorSupport_iff_coprime_squarefree
    {level wModulus divisor cofactor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus) :
    cofactor ∈ selbergCofactorSupport level wModulus divisor ↔
      cofactor ∈ coprimeDivisorSupport (level / divisor)
        (wModulus * divisor) ∧ Squarefree cofactor := by
  constructor
  · intro hCofactor
    exact ⟨selbergCofactorSupport_subset_coprimeDivisorSupport hCofactor,
      (squarefree_mul_iff.mp
        (mem_selbergCofactorSupport.mp hCofactor).2.1).2.2⟩
  · rintro ⟨hCofactor, hSquarefree⟩
    have hCoprimeData := Nat.coprime_mul_iff_left.mp
      (mem_coprimeDivisorSupport.mp hCofactor).2
    exact mem_selbergCofactorSupport.mpr ⟨
      (mem_coprimeDivisorSupport.mp hCofactor).1,
      squarefree_mul_iff.mpr ⟨Nat.coprime_iff_isRelPrime.mp hCoprimeData.2,
        (mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor).2.1,
        hSquarefree⟩,
      hCoprimeData.1⟩

lemma moebius_eq_zero_of_coprime_mem_not_selbergCofactorSupport
    {level wModulus divisor cofactor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus)
    (hCofactor : cofactor ∈ coprimeDivisorSupport (level / divisor)
      (wModulus * divisor))
    (hNotCofactor : cofactor ∉ selbergCofactorSupport level wModulus divisor) :
    ArithmeticFunction.moebius cofactor = 0 := by
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro hSquarefree
  apply hNotCofactor
  have hCoprimeData := Nat.coprime_mul_iff_left.mp
    (mem_coprimeDivisorSupport.mp hCofactor).2
  apply mem_selbergCofactorSupport.mpr
  refine ⟨(mem_coprimeDivisorSupport.mp hCofactor).1, ?_, hCoprimeData.1⟩
  rw [squarefree_mul_iff]
  exact ⟨Nat.coprime_iff_isRelPrime.mp hCoprimeData.2,
    (mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor).2.1, hSquarefree⟩

noncomputable def coprimeMoebiusLogTransform
    (scale : ℝ) (bound modulus : ℕ) : ℝ :=
  ∑ divisor ∈ coprimeDivisorSupport bound modulus,
    ((ArithmeticFunction.moebius divisor : ℝ) / divisor) *
      Real.log (scale / divisor)

noncomputable def coprimeMoebiusReciprocalSum
    (bound modulus : ℕ) : ℝ :=
  ∑ divisor ∈ coprimeDivisorSupport bound modulus,
    (ArithmeticFunction.moebius divisor : ℝ) / divisor

noncomputable def coprimeMoebiusLogReciprocalSum
    (bound modulus : ℕ) : ℝ :=
  ∑ divisor ∈ coprimeDivisorSupport bound modulus,
    ((ArithmeticFunction.moebius divisor : ℝ) / divisor) * Real.log divisor

lemma coprimeMoebiusLogTransform_eq_partialSums
    {scale : ℝ} (hScale : scale ≠ 0) (bound modulus : ℕ) :
    coprimeMoebiusLogTransform scale bound modulus =
      Real.log scale * coprimeMoebiusReciprocalSum bound modulus -
        coprimeMoebiusLogReciprocalSum bound modulus := by
  rw [coprimeMoebiusLogTransform, coprimeMoebiusReciprocalSum,
    coprimeMoebiusLogReciprocalSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro divisor hDivisor
  have hDivisorPositive :=
    (mem_divisorSupport.mp (mem_coprimeDivisorSupport.mp hDivisor).1).1
  have hDivisorNonzero : divisor ≠ 0 := by omega
  rw [Real.log_div hScale (Nat.cast_ne_zero.mpr hDivisorNonzero)]
  ring

lemma coprimeDivisorSupport_zero (modulus : ℕ) :
    coprimeDivisorSupport 0 modulus = ∅ := by
  simp [coprimeDivisorSupport, divisorSupport]

lemma coprimeDivisorSupport_one (modulus : ℕ) :
    coprimeDivisorSupport 1 modulus = {1} := by
  simp [coprimeDivisorSupport, divisorSupport]

lemma coprimeDivisorSupport_modulus_one (bound : ℕ) :
    coprimeDivisorSupport bound 1 = divisorSupport bound := by
  simp [coprimeDivisorSupport]

lemma coprimeMoebiusLogTransform_zero (scale : ℝ) (modulus : ℕ) :
    coprimeMoebiusLogTransform scale 0 modulus = 0 := by
  simp [coprimeMoebiusLogTransform, coprimeDivisorSupport_zero]

lemma coprimeMoebiusLogTransform_one (scale : ℝ) (modulus : ℕ) :
    coprimeMoebiusLogTransform scale 1 modulus = Real.log scale := by
  simp [coprimeMoebiusLogTransform, coprimeDivisorSupport_one]

lemma coprimeMoebiusLogTransform_modulus_one (scale : ℝ) (bound : ℕ) :
    coprimeMoebiusLogTransform scale bound 1 =
      ∑ divisor ∈ divisorSupport bound,
        ((ArithmeticFunction.moebius divisor : ℝ) / divisor) *
          Real.log (scale / divisor) := by
  rw [coprimeMoebiusLogTransform, coprimeDivisorSupport_modulus_one]

lemma selbergCofactor_log_argument
    {level divisor cofactor : ℕ} :
    (level : ℝ) / (divisor * cofactor) =
      ((level : ℝ) / divisor) / cofactor := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

theorem oneFormSelbergCofactorTransform_eq_coprimeMoebiusLogTransform
    {level wModulus divisor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus) :
    oneFormSelbergCofactorTransform level wModulus divisor =
      coprimeMoebiusLogTransform ((level : ℝ) / divisor)
        (level / divisor) (wModulus * divisor) := by
  rw [oneFormSelbergCofactorTransform, coprimeMoebiusLogTransform]
  calc
    (∑ cofactor ∈ selbergCofactorSupport level wModulus divisor,
        ((ArithmeticFunction.moebius cofactor : ℝ) / cofactor) *
          Real.log ((level : ℝ) / (divisor * cofactor))) =
        ∑ cofactor ∈ selbergCofactorSupport level wModulus divisor,
          ((ArithmeticFunction.moebius cofactor : ℝ) / cofactor) *
            Real.log (((level : ℝ) / divisor) / cofactor) := by
      apply Finset.sum_congr rfl
      intro cofactor hCofactor
      rw [selbergCofactor_log_argument]
    _ = _ := by
      apply Finset.sum_subset
        selbergCofactorSupport_subset_coprimeDivisorSupport
      intro cofactor hCofactor hNotCofactor
      rw [show ArithmeticFunction.moebius cofactor = 0 from
        moebius_eq_zero_of_coprime_mem_not_selbergCofactorSupport hDivisor
          hCofactor hNotCofactor]
      simp

theorem oneFormSelbergCofactorTransform_eq_coprimePartialSums
    {level wModulus divisor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus) :
    oneFormSelbergCofactorTransform level wModulus divisor =
      Real.log ((level : ℝ) / divisor) *
          coprimeMoebiusReciprocalSum (level / divisor) (wModulus * divisor) -
        coprimeMoebiusLogReciprocalSum (level / divisor)
          (wModulus * divisor) := by
  rw [oneFormSelbergCofactorTransform_eq_coprimeMoebiusLogTransform hDivisor]
  apply coprimeMoebiusLogTransform_eq_partialSums
  have hDivisorData := mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor
  have hDivisorPositive := (mem_divisorSupport.mp hDivisorData.1).1
  have hDivisorLevel := (mem_divisorSupport.mp hDivisorData.1).2
  have hLevelPositive : 0 < level := lt_of_lt_of_le (by omega) hDivisorLevel
  positivity

theorem oneFormSelbergFactor_eq_coprimeTransformDiagonal
    (level wModulus : ℕ) :
    oneFormSelbergFactor level wModulus =
      ∑ divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
        ((Nat.totient divisor : ℝ) / (divisor : ℝ) ^ 2) *
          coprimeMoebiusLogTransform ((level : ℝ) / divisor)
            (level / divisor) (wModulus * divisor) ^ 2 := by
  rw [oneFormSelbergFactor_eq_reducedCofactorDiagonal]
  apply Finset.sum_congr rfl
  intro divisor hDivisor
  rw [oneFormSelbergCofactorTransform_eq_coprimeMoebiusLogTransform hDivisor]

theorem oneFormSelbergFactor_eq_coprimePartialSumDiagonal
    (level wModulus : ℕ) :
    oneFormSelbergFactor level wModulus =
      ∑ divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
        ((Nat.totient divisor : ℝ) / (divisor : ℝ) ^ 2) *
          (Real.log ((level : ℝ) / divisor) *
              coprimeMoebiusReciprocalSum (level / divisor)
                (wModulus * divisor) -
            coprimeMoebiusLogReciprocalSum (level / divisor)
              (wModulus * divisor)) ^ 2 := by
  rw [oneFormSelbergFactor_eq_reducedCofactorDiagonal]
  apply Finset.sum_congr rfl
  intro divisor hDivisor
  rw [oneFormSelbergCofactorTransform_eq_coprimePartialSums hDivisor]

end Submission.SieveSelbergNormalization
