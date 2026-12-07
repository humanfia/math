import Submission.SieveCRT

open scoped BigOperators

namespace Submission.SieveIndicatorCRT

open Finset
open Submission.SieveExpansion
open Submission.SieveLocal

lemma dvd_mul_iff_dvd_and_dvd_of_coprime
    {first second value : ℕ} (hCoprime : first.Coprime second) :
    first * second ∣ value ↔ first ∣ value ∧ second ∣ value := by
  constructor
  · intro hProduct
    exact ⟨dvd_trans (dvd_mul_right first second) hProduct,
      dvd_trans (dvd_mul_left second first) hProduct⟩
  · rintro ⟨hFirst, hSecond⟩
    exact hCoprime.mul_dvd_of_dvd_of_dvd hFirst hSecond

lemma divisibilityIndicator_mul
    {first second value : ℕ} (hCoprime : first.Coprime second) :
    divisibilityIndicator (first * second) value =
      divisibilityIndicator first value * divisibilityIndicator second value := by
  by_cases hFirst : first ∣ value <;>
    by_cases hSecond : second ∣ value <;>
      simp [divisibilityIndicator, hFirst, hSecond,
        dvd_mul_iff_dvd_and_dvd_of_coprime hCoprime]

def multiplyDivisorPairs (first second : ℕ × ℕ) : ℕ × ℕ :=
  (first.1 * second.1, first.2 * second.2)

lemma divisorPairIndicator_multiply
    {first second : ℕ × ℕ} {value : ℕ}
    (hFirst : first.1.Coprime second.1)
    (hSecond : first.2.Coprime second.2) :
    divisorPairIndicator (multiplyDivisorPairs first second) value =
      divisorPairIndicator first value * divisorPairIndicator second value := by
  unfold divisorPairIndicator multiplyDivisorPairs
  rw [divisibilityIndicator_mul hFirst, divisibilityIndicator_mul hSecond]
  ring

def multiplyAssignments {forms : ℕ}
    (first second : Fin forms → ℕ × ℕ) : Fin forms → ℕ × ℕ :=
  fun index => multiplyDivisorPairs (first index) (second index)

lemma assignmentIndicator_multiply
    {forms : ℕ} {first second : Fin forms → ℕ × ℕ} {values : Fin forms → ℕ}
    (hFirst : ∀ index, (first index).1.Coprime (second index).1)
    (hSecond : ∀ index, (first index).2.Coprime (second index).2) :
    assignmentIndicator (multiplyAssignments first second) values =
      assignmentIndicator first values * assignmentIndicator second values := by
  unfold assignmentIndicator multiplyAssignments
  simp_rw [divisorPairIndicator_multiply (hFirst _) (hSecond _)]
  exact Finset.prod_mul_distrib

lemma dvd_wTricked_val_iff_dvd_quotient_val
    {small middle large wModulus residue : ℕ}
    (hMiddle : 0 < middle) (hLarge : 0 < large)
    (hSmallMiddle : small ∣ middle) (hMiddleLarge : middle ∣ large)
    (value : ZMod large) :
    small ∣ wModulus * value.val + residue ↔
      small ∣ wModulus *
        (ZMod.castHom hMiddleLarge (ZMod middle) value).val + residue := by
  rw [dvd_wTricked_val_iff_castHom_eq_zero hLarge
    (dvd_trans hSmallMiddle hMiddleLarge) value]
  rw [dvd_wTricked_val_iff_castHom_eq_zero hMiddle hSmallMiddle
    (ZMod.castHom hMiddleLarge (ZMod middle) value)]
  have hCast :
      ZMod.castHom (dvd_trans hSmallMiddle hMiddleLarge) (ZMod small) value =
        ZMod.castHom hSmallMiddle (ZMod small)
          (ZMod.castHom hMiddleLarge (ZMod middle) value) := by
    have hComposition := congrArg
      (fun hom : ZMod large →+* ZMod small => hom value)
      (ZMod.castHom_comp hSmallMiddle hMiddleLarge)
    exact hComposition.symm
  rw [hCast]

end Submission.SieveIndicatorCRT
