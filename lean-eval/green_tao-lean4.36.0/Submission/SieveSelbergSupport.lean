import Submission.SieveSelbergDiagonal

open scoped BigOperators

namespace Submission.SieveSelbergSupport

open Finset
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveSelbergDiagonal

theorem oneFormSelbergTransform_eq_zero_of_not_mem
    {level wModulus divisor : ℕ}
    (hDivisor : divisor ∉ wCoprimeSquarefreeDivisorSupport level wModulus) :
    oneFormSelbergTransform level wModulus divisor = 0 := by
  classical
  unfold oneFormSelbergTransform divisorTransform
  apply Finset.sum_eq_zero
  intro value hValue
  rw [if_neg]
  intro hDivisorValue
  apply hDivisor
  have hValueData := mem_wCoprimeSquarefreeDivisorSupport.mp hValue
  exact mem_wCoprimeSquarefreeDivisorSupport.mpr ⟨
    mem_divisorSupport.mpr ⟨
      Nat.pos_of_dvd_of_pos hDivisorValue (mem_divisorSupport.mp hValueData.1).1,
      (Nat.le_of_dvd (mem_divisorSupport.mp hValueData.1).1 hDivisorValue).trans
        (mem_divisorSupport.mp hValueData.1).2⟩,
    Squarefree.squarefree_of_dvd hDivisorValue hValueData.2.1,
    hValueData.2.2.of_dvd_right hDivisorValue⟩

theorem oneFormSelbergFactor_eq_supportedTotientDiagonal
    (level wModulus : ℕ) :
    oneFormSelbergFactor level wModulus =
      ∑ divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
        (Nat.totient divisor : ℝ) *
          oneFormSelbergTransform level wModulus divisor ^ 2 := by
  classical
  rw [oneFormSelbergFactor_eq_totientDiagonal]
  calc
    (∑ divisor ∈ divisorSupport level,
        (Nat.totient divisor : ℝ) *
          oneFormSelbergTransform level wModulus divisor ^ 2) =
        ∑ divisor ∈ divisorSupport level,
          if divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus then
            (Nat.totient divisor : ℝ) *
              oneFormSelbergTransform level wModulus divisor ^ 2
          else 0 := by
      apply Finset.sum_congr rfl
      intro divisor hDivisor
      by_cases hSupported :
          divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus
      · simp [hSupported]
      · rw [if_neg hSupported,
          oneFormSelbergTransform_eq_zero_of_not_mem hSupported]
        simp
    _ = ∑ divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
          (Nat.totient divisor : ℝ) *
            oneFormSelbergTransform level wModulus divisor ^ 2 := by
      rw [← Finset.sum_filter]
      congr 1
      ext divisor
      simp [mem_wCoprimeSquarefreeDivisorSupport]

noncomputable def selbergCofactorSupport
    (level wModulus divisor : ℕ) : Finset ℕ := by
  classical
  exact (divisorSupport (level / divisor)).filter fun cofactor =>
    Squarefree (divisor * cofactor) ∧ wModulus.Coprime cofactor

lemma mem_selbergCofactorSupport
    {level wModulus divisor cofactor : ℕ} :
    cofactor ∈ selbergCofactorSupport level wModulus divisor ↔
      cofactor ∈ divisorSupport (level / divisor) ∧
        Squarefree (divisor * cofactor) ∧ wModulus.Coprime cofactor := by
  simp [selbergCofactorSupport]

theorem oneFormSelbergTransform_eq_cofactorSum
    {level wModulus divisor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus) :
    oneFormSelbergTransform level wModulus divisor =
      ∑ cofactor ∈ selbergCofactorSupport level wModulus divisor,
        sieveCoefficient level (divisor * cofactor) / (divisor * cofactor) := by
  classical
  rw [oneFormSelbergTransform, divisorTransform, ← Finset.sum_filter]
  apply Finset.sum_bij (fun value _ => value / divisor)
  · intro value hValue
    rw [Finset.mem_filter] at hValue
    have hValueData := mem_wCoprimeSquarefreeDivisorSupport.mp hValue.1
    have hDivisorData := mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor
    have hQuotientPositive : 0 < value / divisor :=
      Nat.div_pos (Nat.le_of_dvd (mem_divisorSupport.mp hValueData.1).1 hValue.2)
        (mem_divisorSupport.mp hDivisorData.1).1
    apply mem_selbergCofactorSupport.mpr
    refine ⟨mem_divisorSupport.mpr ⟨hQuotientPositive, ?_⟩, ?_, ?_⟩
    · exact Nat.div_le_div_right (mem_divisorSupport.mp hValueData.1).2
    · simpa [Nat.mul_div_cancel' hValue.2] using hValueData.2.1
    · exact hValueData.2.2.of_dvd_right (Nat.div_dvd_of_dvd hValue.2)
  · intro left hLeft right hRight hEqual
    rw [Finset.mem_filter] at hLeft hRight
    calc
      left = divisor * (left / divisor) := (Nat.mul_div_cancel' hLeft.2).symm
      _ = divisor * (right / divisor) := by rw [hEqual]
      _ = right := Nat.mul_div_cancel' hRight.2
  · intro cofactor hCofactor
    have hCofactorData := mem_selbergCofactorSupport.mp hCofactor
    have hDivisorData := mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor
    refine ⟨divisor * cofactor, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨mem_wCoprimeSquarefreeDivisorSupport.mpr ⟨
        mem_divisorSupport.mpr ⟨Nat.mul_pos
          (mem_divisorSupport.mp hDivisorData.1).1
          (mem_divisorSupport.mp hCofactorData.1).1, ?_⟩,
        hCofactorData.2.1, ?_⟩, Nat.dvd_mul_right divisor cofactor⟩
      · simpa [Nat.mul_comm] using
          Nat.mul_le_of_le_div divisor cofactor level
            (mem_divisorSupport.mp hCofactorData.1).2
      · exact hDivisorData.2.2.mul_right hCofactorData.2.2
    · exact Nat.mul_div_cancel_left cofactor
        (mem_divisorSupport.mp hDivisorData.1).1
  · intro value hValue
    rw [Finset.mem_filter] at hValue
    have hProduct : divisor * (value / divisor) = value :=
      Nat.mul_div_cancel' hValue.2
    rw [← Nat.cast_mul, hProduct]

noncomputable def oneFormSelbergCofactorTransform
    (level wModulus divisor : ℕ) : ℝ :=
  ∑ cofactor ∈ selbergCofactorSupport level wModulus divisor,
    ((ArithmeticFunction.moebius cofactor : ℝ) / cofactor) *
      Real.log ((level : ℝ) / (divisor * cofactor))

lemma sieveCoefficient_mul_eq_moebiusFactors
    {level divisor cofactor : ℕ}
    (hDivisor : 0 < divisor) (hCofactor : 0 < cofactor)
    (hCoprime : divisor.Coprime cofactor) :
    sieveCoefficient level (divisor * cofactor) / (divisor * cofactor) =
      ((ArithmeticFunction.moebius divisor : ℝ) / divisor) *
        (((ArithmeticFunction.moebius cofactor : ℝ) / cofactor) *
          Real.log ((level : ℝ) / (divisor * cofactor))) := by
  have hMoebius :=
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hCoprime
  unfold sieveCoefficient
  rw [hMoebius]
  push_cast
  field_simp

theorem oneFormSelbergTransform_eq_moebiusFactor_mul
    {level wModulus divisor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus) :
    oneFormSelbergTransform level wModulus divisor =
      ((ArithmeticFunction.moebius divisor : ℝ) / divisor) *
        oneFormSelbergCofactorTransform level wModulus divisor := by
  rw [oneFormSelbergTransform_eq_cofactorSum hDivisor,
    oneFormSelbergCofactorTransform, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro cofactor hCofactor
  have hDivisorPositive :=
    (mem_divisorSupport.mp
      (mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor).1).1
  have hCofactorData := mem_selbergCofactorSupport.mp hCofactor
  exact sieveCoefficient_mul_eq_moebiusFactors hDivisorPositive
    (mem_divisorSupport.mp hCofactorData.1).1
    (Nat.coprime_of_squarefree_mul hCofactorData.2.1)

theorem oneFormSelbergFactor_eq_cofactorDiagonal
    (level wModulus : ℕ) :
    oneFormSelbergFactor level wModulus =
      ∑ divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
        (Nat.totient divisor : ℝ) *
          (∑ cofactor ∈ selbergCofactorSupport level wModulus divisor,
            sieveCoefficient level (divisor * cofactor) /
              (divisor * cofactor)) ^ 2 := by
  rw [oneFormSelbergFactor_eq_supportedTotientDiagonal]
  apply Finset.sum_congr rfl
  intro divisor hDivisor
  rw [oneFormSelbergTransform_eq_cofactorSum hDivisor]

theorem oneFormSelbergFactor_eq_factoredCofactorDiagonal
    (level wModulus : ℕ) :
    oneFormSelbergFactor level wModulus =
      ∑ divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
        (Nat.totient divisor : ℝ) *
          ((ArithmeticFunction.moebius divisor : ℝ) / divisor) ^ 2 *
            oneFormSelbergCofactorTransform level wModulus divisor ^ 2 := by
  rw [oneFormSelbergFactor_eq_supportedTotientDiagonal]
  apply Finset.sum_congr rfl
  intro divisor hDivisor
  rw [oneFormSelbergTransform_eq_moebiusFactor_mul hDivisor, mul_pow]
  ring

lemma moebius_divisor_factor_sq
    {level wModulus divisor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus) :
    ((ArithmeticFunction.moebius divisor : ℝ) / divisor) ^ 2 =
      1 / (divisor : ℝ) ^ 2 := by
  rw [div_pow]
  have hMoebius :
      ((ArithmeticFunction.moebius divisor : ℝ) ^ 2) = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
      (mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor).2.1
  rw [hMoebius]

theorem oneFormSelbergFactor_eq_reducedCofactorDiagonal
    (level wModulus : ℕ) :
    oneFormSelbergFactor level wModulus =
      ∑ divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
        ((Nat.totient divisor : ℝ) / (divisor : ℝ) ^ 2) *
          oneFormSelbergCofactorTransform level wModulus divisor ^ 2 := by
  rw [oneFormSelbergFactor_eq_factoredCofactorDiagonal]
  apply Finset.sum_congr rfl
  intro divisor hDivisor
  rw [moebius_divisor_factor_sq hDivisor]
  ring

end Submission.SieveSelbergSupport
