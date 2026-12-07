import Submission.SieveSelectionDensityDecay
import Submission.SieveShiftedLocalBound

noncomputable section

open scoped BigOperators

namespace Submission.SieveShiftedSelectionLocal

open Finset
open Submission.FiniteAverage
open Submission.SieveExpansion
open Submission.SieveHyperplane
open Submission.SieveSelectionDensityDecay
open Submission.SieveSelectionPattern
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedLocalBound

def SelectedSetShiftCollisionAtPrime {ambient terms : ℕ} (prime : ℕ)
    (shifts : Fin terms → ZMod ambient) (selected : Finset (Fin terms)) : Prop :=
  ∃ first ∈ selected, ∃ second ∈ selected, first ≠ second ∧
    ((shifts first).val : ZMod prime) = (shifts second).val

noncomputable def shiftedSelectedSetLocalInteractionBound
    {ambient terms : ℕ} (prime : ℕ) (shifts : Fin terms → ZMod ambient)
    (selected : Finset (Fin terms)) : ℝ := by
  classical
  exact 2 * ((1 : ℝ) / prime) ^ 2 +
    if SelectedSetShiftCollisionAtPrime prime shifts selected then
      2 * ((1 : ℝ) / prime)
    else 0

lemma shiftedSelectedSetLocalInteractionBound_nonnegative
    {ambient terms prime : ℕ} (shifts : Fin terms → ZMod ambient)
    (selected : Finset (Fin terms)) :
    0 ≤ shiftedSelectedSetLocalInteractionBound prime shifts selected := by
  unfold shiftedSelectedSetLocalInteractionBound
  split_ifs <;> positivity

theorem shifted_selectedSetActualDensity_le_one_div
    {ambient terms prime wModulus residue : ℕ}
    (hPrime : prime.Prime) (hPrimeW : ¬prime ∣ wModulus)
    (shifts : Fin terms → ZMod ambient) (selected : Finset (Fin terms))
    (hNonempty : selected.Nonempty) :
    selectedSetActualDensity wModulus residue (shiftedFamily shifts)
      prime selected ≤ 1 / prime := by
  obtain ⟨index, hIndex⟩ := hNonempty
  rw [selectedSetActualDensity, dif_pos hPrime]
  calc
    configurationAverage hPrime.pos (fun point =>
        ∏ selectedIndex ∈ selected,
          divisibilityIndicator prime
            (wModulus *
              ((shiftedFamily shifts selectedIndex).evalMod point).val + residue)) ≤
        configurationAverage hPrime.pos (fun point =>
          divisibilityIndicator prime
            (wModulus * ((shiftedFamily shifts index).evalMod point).val + residue)) := by
      apply configurationAverage_mono
      intro point
      rw [← Finset.insert_erase hIndex,
        Finset.prod_insert (Finset.notMem_erase _ _)]
      apply mul_le_of_le_one_right
      · exact divisibilityIndicator_nonnegative _ _
      · apply Finset.prod_le_one₀
        · intro other hOther
          exact divisibilityIndicator_nonnegative _ _
        · intro other hOther
          exact divisibilityIndicator_le_one _ _
    _ = 1 / prime := configurationAverage_wTricked_divisibilityIndicator
      hPrime hPrimeW (shiftedFamily shifts index)
        (shiftedFamily_hasNonzeroLinearPartMod hPrime shifts index)

theorem shifted_selectedSetActualDensity_eq_zero_of_selected_ne
    {ambient terms prime wModulus residue : ℕ}
    (hPrime : prime.Prime) (hPrimeW : ¬prime ∣ wModulus)
    (shifts : Fin terms → ZMod ambient) (selected : Finset (Fin terms))
    {first second : Fin terms} (hFirst : first ∈ selected)
    (hSecond : second ∈ selected)
    (hNe : ((shifts first).val : ZMod prime) ≠ (shifts second).val) :
    selectedSetActualDensity wModulus residue (shiftedFamily shifts)
      prime selected = 0 := by
  have hPairAverage := configurationAverage_wTricked_shift_pair_eq_zero
    (residue := residue) hPrime hPrimeW hNe
  rw [selectedSetActualDensity, dif_pos hPrime]
  apply le_antisymm
  · calc
      configurationAverage hPrime.pos (fun point =>
          ∏ index ∈ selected,
            divisibilityIndicator prime
              (wModulus *
                ((shiftedFamily shifts index).evalMod point).val + residue)) ≤
          configurationAverage hPrime.pos (fun point =>
            divisibilityIndicator prime
                (wModulus *
                  ((shiftedFamily shifts first).evalMod point).val + residue) *
              divisibilityIndicator prime
                (wModulus *
                  ((shiftedFamily shifts second).evalMod point).val + residue)) := by
        apply configurationAverage_mono
        intro point
        by_cases hIndices : first = second
        · subst second
          exact (hNe rfl).elim
        · have hSecondErase : second ∈ selected.erase first := by
            simp [hSecond, Ne.symm hIndices]
          rw [← Finset.insert_erase hFirst,
            Finset.prod_insert (Finset.notMem_erase _ _)]
          rw [← Finset.insert_erase hSecondErase,
            Finset.prod_insert (Finset.notMem_erase _ _)]
          have hRemainingLeOne :
              (∏ index ∈ (selected.erase first).erase second,
                divisibilityIndicator prime
                  (wModulus *
                    ((shiftedFamily shifts index).evalMod point).val + residue)) ≤ 1 := by
            apply Finset.prod_le_one₀
            · intro index hIndex
              exact divisibilityIndicator_nonnegative _ _
            · intro index hIndex
              exact divisibilityIndicator_le_one _ _
          have hFirstNonnegative := divisibilityIndicator_nonnegative prime
            (wModulus * ((shiftedFamily shifts first).evalMod point).val + residue)
          have hSecondNonnegative := divisibilityIndicator_nonnegative prime
            (wModulus * ((shiftedFamily shifts second).evalMod point).val + residue)
          calc
            _ = (divisibilityIndicator prime
                    (wModulus *
                      ((shiftedFamily shifts first).evalMod point).val + residue) *
                  divisibilityIndicator prime
                    (wModulus *
                      ((shiftedFamily shifts second).evalMod point).val + residue)) *
                (∏ index ∈ (selected.erase first).erase second,
                  divisibilityIndicator prime
                    (wModulus *
                      ((shiftedFamily shifts index).evalMod point).val + residue)) := by
              ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hRemainingLeOne
              (mul_nonneg hFirstNonnegative hSecondNonnegative)
            _ = _ := by ring
      _ = 0 := hPairAverage
  · apply configurationAverage_nonneg
    intro point
    exact Finset.prod_nonneg fun index hIndex =>
      divisibilityIndicator_nonnegative _ _

lemma shifted_selectedSetActualDensity_eq_one_div_of_card_eq_one
    {ambient terms prime wModulus residue : ℕ}
    (hPrime : prime.Prime) (hPrimeW : ¬prime ∣ wModulus)
    (shifts : Fin terms → ZMod ambient) (selected : Finset (Fin terms))
    (hOne : selected.card = 1) :
    selectedSetActualDensity wModulus residue (shiftedFamily shifts)
      prime selected = 1 / prime := by
  obtain ⟨index, rfl⟩ := Finset.card_eq_one.mp hOne
  rw [selectedSetActualDensity, dif_pos hPrime]
  simp only [Finset.prod_singleton]
  exact configurationAverage_wTricked_divisibilityIndicator
    hPrime hPrimeW (shiftedFamily shifts index)
      (shiftedFamily_hasNonzeroLinearPartMod hPrime shifts index)

theorem shifted_selectedSetDensityDifference_abs_le_localInteractionBound
    {ambient terms prime wModulus residue : ℕ}
    (hPrime : prime.Prime) (hPrimeW : ¬prime ∣ wModulus)
    (shifts : Fin terms → ZMod ambient) (selected : Finset (Fin terms)) :
    |selectedSetActualDensity wModulus residue (shiftedFamily shifts)
        prime selected - selectedSetIndependentDensity prime selected| ≤
      shiftedSelectedSetLocalInteractionBound prime shifts selected := by
  by_cases hZero : selected.card = 0
  · rw [selectedSetActualDensity_eq_one_of_card_eq_zero
      hPrime (shiftedFamily shifts) selected hZero,
      selectedSetIndependentDensity_eq_one_of_card_eq_zero selected hZero,
      sub_self, abs_zero]
    exact shiftedSelectedSetLocalInteractionBound_nonnegative shifts selected
  by_cases hOne : selected.card = 1
  · rw [shifted_selectedSetActualDensity_eq_one_div_of_card_eq_one
      hPrime hPrimeW shifts selected hOne,
      selectedSetIndependentDensity_eq_one_div_of_card_eq_one selected hOne,
      sub_self, abs_zero]
    exact shiftedSelectedSetLocalInteractionBound_nonnegative shifts selected
  have hTwo : 2 ≤ selected.card := by omega
  have hActualNonnegative := selectedSetActualDensity_nonnegative
    (wModulus := wModulus) (residue := residue)
    hPrime (shiftedFamily shifts) selected
  have hIndependentNonnegative :=
    selectedSetIndependentDensity_nonnegative (prime := prime) selected
  have hIndependentBound :=
    selectedSetIndependentDensity_le_one_div_sq_of_two_le_card
      hPrime selected hTwo
  by_cases hCollision : SelectedSetShiftCollisionAtPrime prime shifts selected
  · rw [shiftedSelectedSetLocalInteractionBound, if_pos hCollision]
    have hActualBound := shifted_selectedSetActualDensity_le_one_div
      (residue := residue) hPrime hPrimeW shifts selected
        (Finset.card_pos.mp (by omega))
    calc
      |_ - _| ≤ selectedSetActualDensity wModulus residue (shiftedFamily shifts)
            prime selected + selectedSetIndependentDensity prime selected :=
        (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
      _ ≤ (1 : ℝ) / prime + ((1 : ℝ) / prime) ^ 2 :=
        add_le_add hActualBound hIndependentBound
      _ ≤ 2 * ((1 : ℝ) / prime) ^ 2 + 2 * ((1 : ℝ) / prime) := by
        nlinarith [sq_nonneg ((1 : ℝ) / prime)]
  · rw [shiftedSelectedSetLocalInteractionBound, if_neg hCollision, add_zero]
    obtain ⟨first, hFirst, second, hSecond, hNe⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < selected.card)
    have hShiftNe : ((shifts first).val : ZMod prime) ≠
        (shifts second).val := by
      intro hShift
      exact hCollision ⟨first, hFirst, second, hSecond, hNe, hShift⟩
    have hActualZero := shifted_selectedSetActualDensity_eq_zero_of_selected_ne
      (residue := residue) hPrime hPrimeW shifts selected hFirst hSecond hShiftNe
    rw [hActualZero, zero_sub, abs_neg, abs_of_nonneg hIndependentNonnegative]
    exact hIndependentBound.trans (by
      nlinarith [sq_nonneg ((1 : ℝ) / prime)])

end Submission.SieveShiftedSelectionLocal
