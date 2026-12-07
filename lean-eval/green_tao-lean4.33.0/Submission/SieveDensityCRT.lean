import Submission.SieveIndicatorCRT

open scoped BigOperators

namespace Submission.SieveDensityCRT

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.SieveCRT
open Submission.SieveExpansion
open Submission.SieveIndicatorCRT
open Submission.SieveLocal

lemma divisibilityIndicator_wTrick_quotient
    {small middle large wModulus residue : ℕ}
    (hMiddle : 0 < middle) (hLarge : 0 < large)
    (hSmallMiddle : small ∣ middle) (hMiddleLarge : middle ∣ large)
    (value : ZMod large) :
    divisibilityIndicator small (wModulus * value.val + residue) =
      divisibilityIndicator small (wModulus *
        (ZMod.castHom hMiddleLarge (ZMod middle) value).val + residue) := by
  unfold divisibilityIndicator
  congr 1
  apply propext
  exact dvd_wTricked_val_iff_dvd_quotient_val hMiddle hLarge
    hSmallMiddle hMiddleLarge value

lemma divisorPairIndicator_wTrick_quotient
    {middle large wModulus residue : ℕ}
    (hMiddle : 0 < middle) (hLarge : 0 < large)
    (pair : ℕ × ℕ) (hFirst : pair.1 ∣ middle) (hSecond : pair.2 ∣ middle)
    (hMiddleLarge : middle ∣ large) (value : ZMod large) :
    divisorPairIndicator pair (wModulus * value.val + residue) =
      divisorPairIndicator pair (wModulus *
        (ZMod.castHom hMiddleLarge (ZMod middle) value).val + residue) := by
  unfold divisorPairIndicator
  rw [divisibilityIndicator_wTrick_quotient hMiddle hLarge hFirst hMiddleLarge,
    divisibilityIndicator_wTrick_quotient hMiddle hLarge hSecond hMiddleLarge]

lemma assignmentIndicator_wTrick_quotient
    {arity forms middle large wModulus residue : ℕ}
    (hMiddle : 0 < middle) (hLarge : 0 < large)
    (assignment : Fin forms → ℕ × ℕ)
    (hFirst : ∀ index, (assignment index).1 ∣ middle)
    (hSecond : ∀ index, (assignment index).2 ∣ middle)
    (hMiddleLarge : middle ∣ large)
    (family : Fin forms → AffineForm arity)
    (point : Fin arity → ZMod large) :
    assignmentIndicator assignment
        (wTrickedFormValue wModulus residue family point) =
      assignmentIndicator assignment
        (wTrickedFormValue wModulus residue family
          (fun index => ZMod.castHom hMiddleLarge (ZMod middle) (point index))) := by
  unfold assignmentIndicator wTrickedFormValue
  apply Finset.prod_congr rfl
  intro index hIndex
  rw [← castHom_evalMod hMiddleLarge]
  exact divisorPairIndicator_wTrick_quotient hMiddle hLarge
    (assignment index) (hFirst index) (hSecond index) hMiddleLarge _

lemma simultaneousDivisibilityDensity_multiply_crt
    {arity forms firstModulus secondModulus wModulus residue : ℕ}
    (hFirstModulus : 0 < firstModulus) (hSecondModulus : 0 < secondModulus)
    (hCoprime : firstModulus.Coprime secondModulus)
    (firstAssignment secondAssignment : Fin forms → ℕ × ℕ)
    (hFirstFirst : ∀ index, (firstAssignment index).1 ∣ firstModulus)
    (hFirstSecond : ∀ index, (firstAssignment index).2 ∣ firstModulus)
    (hSecondFirst : ∀ index, (secondAssignment index).1 ∣ secondModulus)
    (hSecondSecond : ∀ index, (secondAssignment index).2 ∣ secondModulus)
    (family : Fin forms → AffineForm arity) :
    sieveConfigurationDensity (Nat.mul_pos hFirstModulus hSecondModulus)
        wModulus residue family
        (multiplyAssignments firstAssignment secondAssignment) =
      sieveConfigurationDensity hFirstModulus wModulus residue family firstAssignment *
        sieveConfigurationDensity hSecondModulus wModulus residue family secondAssignment := by
  let hProduct : 0 < firstModulus * secondModulus :=
    Nat.mul_pos hFirstModulus hSecondModulus
  have hFirstCoprime (index : Fin forms) :
      (firstAssignment index).1.Coprime (secondAssignment index).1 :=
    Nat.Coprime.of_dvd (hFirstFirst index) (hSecondFirst index) hCoprime
  have hSecondCoprime (index : Fin forms) :
      (firstAssignment index).2.Coprime (secondAssignment index).2 :=
    Nat.Coprime.of_dvd (hFirstSecond index) (hSecondSecond index) hCoprime
  have hPointwise :
      (fun point : Fin arity → ZMod (firstModulus * secondModulus) =>
        assignmentIndicator (multiplyAssignments firstAssignment secondAssignment)
          (wTrickedFormValue wModulus residue family point)) =
      fun point =>
        assignmentIndicator firstAssignment
            (wTrickedFormValue wModulus residue family
              (configurationChineseRemainder hCoprime point).1) *
          assignmentIndicator secondAssignment
            (wTrickedFormValue wModulus residue family
              (configurationChineseRemainder hCoprime point).2) := by
    funext point
    rw [assignmentIndicator_multiply hFirstCoprime hSecondCoprime]
    rw [assignmentIndicator_wTrick_quotient hFirstModulus hProduct firstAssignment
      hFirstFirst hFirstSecond (dvd_mul_right firstModulus secondModulus) family point]
    rw [assignmentIndicator_wTrick_quotient hSecondModulus hProduct secondAssignment
      hSecondFirst hSecondSecond (dvd_mul_left secondModulus firstModulus) family point]
    have hFirstPoint :
        (fun index => ZMod.castHom (dvd_mul_right firstModulus secondModulus)
          (ZMod firstModulus) (point index)) =
          (configurationChineseRemainder hCoprime point).1 := by
      funext index
      exact (configurationChineseRemainder_fst_eq_castHom hCoprime point index).symm
    have hSecondPoint :
        (fun index => ZMod.castHom (dvd_mul_left secondModulus firstModulus)
          (ZMod secondModulus) (point index)) =
          (configurationChineseRemainder hCoprime point).2 := by
      funext index
      exact (configurationChineseRemainder_snd_eq_castHom hCoprime point index).symm
    rw [hFirstPoint, hSecondPoint]
  unfold sieveConfigurationDensity simultaneousDivisibilityDensity
  rw [hPointwise]
  exact configurationAverage_crt_independentProduct hFirstModulus hSecondModulus
    hCoprime
    (fun point => assignmentIndicator firstAssignment
      (wTrickedFormValue wModulus residue family point))
    (fun point => assignmentIndicator secondAssignment
      (wTrickedFormValue wModulus residue family point))

end Submission.SieveDensityCRT
