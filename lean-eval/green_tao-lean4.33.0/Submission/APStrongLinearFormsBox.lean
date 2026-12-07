import Submission.APLinearFormsCenteredBox

open scoped BigOperators

namespace Submission.APStrongLinearFormsBox

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.Transference
open Submission.APLinearFormsBudget
open Submission.APLinearForms
open Submission.APLinearFormsEstimate
open Submission.APLinearFormsCenteredBox

theorem selected_apBlowup_configurationAverage_le_two
    {length modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error : ℝ} (hError : error ≤ 1) {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (selected : Finset (APBlowupAddress length)) :
    configurationAverage (Fact.out : modulus.Prime).pos
        (fun point : Fin (length * 2) → ZMod modulus =>
          ∏ address ∈ selected,
            majorant ((apBlowupForm address).evalMod point)) ≤ 2 := by
  have hClose := selected_apBlowup_configurationAverage hLength hLengthModulus
    hLinearForms selected
  have hUpper := le_trans (le_abs_self
    (configurationAverage (Fact.out : modulus.Prime).pos
      (fun point : Fin (length * 2) → ZMod modulus =>
        ∏ address ∈ selected,
          majorant ((apBlowupForm address).evalMod point)) - 1)) hClose
  linarith

theorem fixedOmission_centered_weighted_configurationAverage_abs_le
    {length modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error : ℝ} (hError : 0 ≤ error) {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (omitted : Fin length) (extra : Finset (APBlowupAddress length))
    (hDisjoint : Disjoint extra (fixedOmissionAddresses length omitted)) :
    |configurationAverage (Fact.out : modulus.Prime).pos
        (fun point : Fin (length * 2) → ZMod modulus =>
          (∏ address ∈ fixedOmissionAddresses length omitted,
            (majorant ((apBlowupForm address).evalMod point) - 1)) *
          ∏ address ∈ extra,
            majorant ((apBlowupForm address).evalMod point))| ≤
      (centeredBoxExpansionCount length : ℝ) * error := by
  classical
  let support := fixedOmissionAddresses length omitted
  let average : Finset (APBlowupAddress length) → ℝ := fun selected =>
    configurationAverage (Fact.out : modulus.Prime).pos
      (fun point : Fin (length * 2) → ZMod modulus =>
        (∏ address ∈ support \ selected,
          majorant ((apBlowupForm address).evalMod point)) *
        ∏ address ∈ extra,
          majorant ((apBlowupForm address).evalMod point))
  have hExpanded :
      configurationAverage (Fact.out : modulus.Prime).pos
          (fun point : Fin (length * 2) → ZMod modulus =>
            (∏ address ∈ support,
              (majorant ((apBlowupForm address).evalMod point) - 1)) *
            ∏ address ∈ extra,
              majorant ((apBlowupForm address).evalMod point)) =
        ∑ selected ∈ support.powerset,
          (-1 : ℝ) ^ selected.card * average selected := by
    have hPointwise :
        (fun point : Fin (length * 2) → ZMod modulus =>
          (∏ address ∈ support,
            (majorant ((apBlowupForm address).evalMod point) - 1)) *
          ∏ address ∈ extra,
            majorant ((apBlowupForm address).evalMod point)) =
        (fun point => ∑ selected ∈ support.powerset,
          (-1 : ℝ) ^ selected.card *
            ((∏ address ∈ support \ selected,
              majorant ((apBlowupForm address).evalMod point)) *
            ∏ address ∈ extra,
              majorant ((apBlowupForm address).evalMod point))) := by
      funext point
      rw [show (∏ address ∈ support,
          (majorant ((apBlowupForm address).evalMod point) - 1)) =
          ∑ selected ∈ support.powerset,
            (-1 : ℝ) ^ selected.card *
              ∏ address ∈ support \ selected,
                majorant ((apBlowupForm address).evalMod point) by
        simpa only [support] using
          fixedOmission_centeredProduct_expansion omitted majorant point]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro selected hSelected
      ring
    rw [hPointwise, configurationAverage_finset_sum]
    apply Finset.sum_congr rfl
    intro selected hSelected
    rw [configurationAverage_smul]
  have hClose : ∀ selected ∈ support.powerset,
      |average selected - 1| ≤ error := by
    intro selected hSelected
    have hSubset : support \ selected ⊆ support := Finset.sdiff_subset
    have hTermDisjoint : Disjoint (support \ selected) extra :=
      hDisjoint.symm.mono hSubset (fun _ hMember => hMember)
    have hEstimate := selected_apBlowup_configurationAverage hLength hLengthModulus
      hLinearForms ((support \ selected) ∪ extra)
    rw [show (fun point : Fin (length * 2) → ZMod modulus =>
        ∏ address ∈ (support \ selected) ∪ extra,
          majorant ((apBlowupForm address).evalMod point)) =
        (fun point =>
          (∏ address ∈ support \ selected,
            majorant ((apBlowupForm address).evalMod point)) *
          ∏ address ∈ extra,
            majorant ((apBlowupForm address).evalMod point)) by
      funext point
      rw [Finset.prod_union hTermDisjoint]] at hEstimate
    exact hEstimate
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
            rw [show (∑ selected ∈ support.powerset,
              (-1 : ℝ) ^ selected.card) = 0 by
                simpa only [support] using
                  fixedOmission_alternatingSum_eq_zero omitted,
              add_zero]
  change |configurationAverage (Fact.out : modulus.Prime).pos
      (fun point : Fin (length * 2) → ZMod modulus =>
        (∏ address ∈ support,
          (majorant ((apBlowupForm address).evalMod point) - 1)) *
        ∏ address ∈ extra,
          majorant ((apBlowupForm address).evalMod point))| ≤ _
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

end Submission.APStrongLinearFormsBox
