import Submission.APLinearFormsEstimate

noncomputable section

open scoped BigOperators

namespace Submission.APLinearFormsCenteredBox

open Submission.FiniteAverage
open Submission.APLinearFormsBudget
open Submission.APLinearForms
open Submission.APLinearFormsEstimate

def fixedOmissionAddresses (length : ℕ) (omitted : Fin length) :
    Finset (APBlowupAddress length) :=
  Finset.univ.filter fun address => address.1 = omitted

lemma fixedOmissionAddresses_nonempty {length : ℕ} (omitted : Fin length) :
    (fixedOmissionAddresses length omitted).Nonempty := by
  classical
  let selection : {index : Fin length // index ≠ omitted} → Fin 2 := fun _ => 0
  let address : APBlowupAddress length := ⟨omitted, selection⟩
  exact ⟨address, by simp [fixedOmissionAddresses, address]⟩

lemma fixedOmissionAddresses_card_le (length : ℕ) (omitted : Fin length) :
    (fixedOmissionAddresses length omitted).card ≤ length * 2 ^ length := by
  exact (Finset.card_le_univ _).trans (card_APBlowupAddress_le length)

def centeredBoxExpansionCount (length : ℕ) : ℕ :=
  2 ^ (length * 2 ^ length)

lemma fixedOmissionAddresses_powerset_card_le (length : ℕ) (omitted : Fin length) :
    (fixedOmissionAddresses length omitted).powerset.card ≤
      centeredBoxExpansionCount length := by
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by omega) (fixedOmissionAddresses_card_le length omitted)

lemma fixedOmission_centeredProduct_expansion {length modulus : ℕ}
    (omitted : Fin length) (majorant : ZMod modulus → ℝ)
    (point : Fin (length * 2) → ZMod modulus) :
    (∏ address ∈ fixedOmissionAddresses length omitted,
        (majorant ((apBlowupForm address).evalMod point) - 1)) =
      ∑ selected ∈ (fixedOmissionAddresses length omitted).powerset,
        (-1 : ℝ) ^ selected.card *
          ∏ address ∈ fixedOmissionAddresses length omitted \ selected,
            majorant ((apBlowupForm address).evalMod point) := by
  classical
  simpa using Finset.prod_sub
    (fun address => majorant ((apBlowupForm address).evalMod point))
    (fun _address => (1 : ℝ)) (fixedOmissionAddresses length omitted)

lemma fixedOmission_alternatingSum_eq_zero {length : ℕ} (omitted : Fin length) :
    ∑ selected ∈ (fixedOmissionAddresses length omitted).powerset,
      (-1 : ℝ) ^ selected.card = 0 := by
  classical
  have hExpansion := Finset.prod_sub
    (fun _address : APBlowupAddress length => (1 : ℝ))
    (fun _address => (1 : ℝ)) (fixedOmissionAddresses length omitted)
  simpa [fixedOmissionAddresses_nonempty omitted |>.ne_empty] using hExpansion.symm

theorem fixedOmission_centered_configurationAverage_abs_le
    {length modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error : ℝ} (hError : 0 ≤ error) {majorant : ZMod modulus → ℝ}
    (hLinearForms : Submission.Pseudorandom.LinearFormsConditionWithin
      (apLinearFormsBudget length) error modulus
        (Fact.out : modulus.Prime).pos majorant)
    (omitted : Fin length) :
    |configurationAverage (Fact.out : modulus.Prime).pos
        (fun point : Fin (length * 2) → ZMod modulus =>
          ∏ address ∈ fixedOmissionAddresses length omitted,
            (majorant ((apBlowupForm address).evalMod point) - 1))| ≤
      (centeredBoxExpansionCount length : ℝ) * error := by
  classical
  let support := fixedOmissionAddresses length omitted
  let average : Finset (APBlowupAddress length) → ℝ := fun selected =>
    configurationAverage (Fact.out : modulus.Prime).pos
      (fun point : Fin (length * 2) → ZMod modulus =>
        ∏ address ∈ support \ selected,
          majorant ((apBlowupForm address).evalMod point))
  have hExpanded :
      configurationAverage (Fact.out : modulus.Prime).pos
          (fun point : Fin (length * 2) → ZMod modulus =>
            ∏ address ∈ support,
              (majorant ((apBlowupForm address).evalMod point) - 1)) =
        ∑ selected ∈ support.powerset,
          (-1 : ℝ) ^ selected.card * average selected := by
    simp only [support, fixedOmission_centeredProduct_expansion]
    rw [Submission.Transference.configurationAverage_finset_sum]
    apply Finset.sum_congr rfl
    intro selected hSelected
    rw [configurationAverage_smul]
  have hClose : ∀ selected ∈ support.powerset,
      |average selected - 1| ≤ error := by
    intro selected hSelected
    exact selected_apBlowup_configurationAverage hLength hLengthModulus
      hLinearForms (support \ selected)
  have hRecenter :
      (∑ selected ∈ support.powerset,
        (-1 : ℝ) ^ selected.card * average selected) =
      ∑ selected ∈ support.powerset,
        (-1 : ℝ) ^ selected.card * (average selected - 1) := by
    calc
      (∑ selected ∈ support.powerset,
          (-1 : ℝ) ^ selected.card * average selected) =
          (∑ selected ∈ support.powerset,
            ((-1 : ℝ) ^ selected.card * (average selected - 1) +
              (-1 : ℝ) ^ selected.card)) := by
            apply Finset.sum_congr rfl
            intro selected _
            ring
      _ = (∑ selected ∈ support.powerset,
            (-1 : ℝ) ^ selected.card * (average selected - 1)) +
          ∑ selected ∈ support.powerset, (-1 : ℝ) ^ selected.card := by
            rw [Finset.sum_add_distrib]
      _ = ∑ selected ∈ support.powerset,
            (-1 : ℝ) ^ selected.card * (average selected - 1) := by
            rw [show (∑ selected ∈ support.powerset, (-1 : ℝ) ^ selected.card) = 0 by
              simpa only [support] using fixedOmission_alternatingSum_eq_zero omitted,
              add_zero]
  rw [hExpanded, hRecenter]
  calc
    |∑ selected ∈ support.powerset,
        (-1 : ℝ) ^ selected.card * (average selected - 1)| ≤
        ∑ selected ∈ support.powerset,
          |(-1 : ℝ) ^ selected.card * (average selected - 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _selected ∈ support.powerset, error := by
      apply Finset.sum_le_sum
      intro selected hSelected
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
        hClose selected hSelected
    _ = (support.powerset.card : ℝ) * error := by simp
    _ ≤ (centeredBoxExpansionCount length : ℝ) * error := by
      have hCard : (support.powerset.card : ℝ) ≤
          centeredBoxExpansionCount length := by
        exact_mod_cast fixedOmissionAddresses_powerset_card_le length omitted
      exact mul_le_mul_of_nonneg_right hCard hError

end Submission.APLinearFormsCenteredBox
