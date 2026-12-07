import Submission.SieveLocalEstimate

open scoped BigOperators

namespace Submission.SieveShiftedFamilyLocal

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.SieveExpansion
open Submission.SieveEffective
open Submission.SieveHyperplane
open Submission.SieveLocalPrime
open Submission.SievePrimewise

def shiftedForm {ambient : ℕ} (shift : ZMod ambient) : AffineForm 1 where
  constant := shift.val
  coefficient := fun _ => 1

def shiftedFamily {ambient terms : ℕ} (shifts : Fin terms → ZMod ambient) :
    Fin terms → AffineForm 1 :=
  fun index => shiftedForm (shifts index)

@[simp] lemma shiftedForm_constant {ambient : ℕ} (shift : ZMod ambient) :
    (shiftedForm shift).constant = shift.val := rfl

@[simp] lemma shiftedForm_coefficient {ambient : ℕ} (shift : ZMod ambient)
    (index : Fin 1) :
    (shiftedForm shift).coefficient index = 1 := rfl

@[simp] lemma shiftedForm_evalMod {ambient modulus : ℕ} (shift : ZMod ambient)
    (point : Fin 1 → ZMod modulus) :
    (shiftedForm shift).evalMod point = point 0 + shift.val := by
  simp [shiftedForm, AffineForm.evalMod, add_comm]

@[simp] lemma shiftedForm_evalMod_ambient {ambient : ℕ} (hAmbient : 0 < ambient)
    (shift : ZMod ambient)
    (point : Fin 1 → ZMod ambient) :
    (shiftedForm shift).evalMod point = point 0 + shift := by
  letI : NeZero ambient := ⟨hAmbient.ne'⟩
  rw [shiftedForm_evalMod, ZMod.natCast_zmod_val]

lemma shiftedForm_hasNonzeroLinearPartMod {ambient prime : ℕ}
    (hPrime : prime.Prime) (shift : ZMod ambient) :
    AffineForm.HasNonzeroLinearPartMod (N := prime) (shiftedForm shift) := by
  letI : Fact prime.Prime := ⟨hPrime⟩
  refine ⟨0, ?_⟩
  simpa only [shiftedForm_coefficient, Int.cast_one] using
    (one_ne_zero : (1 : ZMod prime) ≠ 0)

lemma shiftedFamily_hasNonzeroLinearPartMod {ambient terms prime : ℕ}
    (hPrime : prime.Prime) (shifts : Fin terms → ZMod ambient) :
    ∀ index, AffineForm.HasNonzeroLinearPartMod (N := prime)
      (shiftedFamily shifts index) := by
  intro index
  exact shiftedForm_hasNonzeroLinearPartMod hPrime (shifts index)

lemma shiftedForm_evalMod_ne_of_shift_ne {ambient prime : ℕ}
    {first second : ZMod ambient}
    (hNe : (first.val : ZMod prime) ≠ second.val)
    (point : Fin 1 → ZMod prime) :
    (shiftedForm first).evalMod point ≠ (shiftedForm second).evalMod point := by
  simp only [shiftedForm_evalMod]
  intro hEqual
  exact hNe (add_left_cancel hEqual)

theorem configurationAverage_wTricked_shift_pair_eq_zero
    {ambient prime wModulus residue : ℕ} (hPrime : prime.Prime)
    (hPrimeW : ¬prime ∣ wModulus) {first second : ZMod ambient}
    (hNe : (first.val : ZMod prime) ≠ second.val) :
    configurationAverage hPrime.pos (fun point : Fin 1 → ZMod prime =>
        divisibilityIndicator prime
            (wModulus * ((shiftedForm first).evalMod point).val + residue) *
          divisibilityIndicator prime
            (wModulus * ((shiftedForm second).evalMod point).val + residue)) = 0 := by
  letI : Fact prime.Prime := ⟨hPrime⟩
  letI : NeZero prime := ⟨hPrime.ne_zero⟩
  have hWNonzero : (wModulus : ZMod prime) ≠ 0 := by
    intro hZero
    exact hPrimeW ((ZMod.natCast_eq_zero_iff wModulus prime).mp hZero)
  have hPointwise : (fun point : Fin 1 → ZMod prime =>
      divisibilityIndicator prime
          (wModulus * ((shiftedForm first).evalMod point).val + residue) *
        divisibilityIndicator prime
          (wModulus * ((shiftedForm second).evalMod point).val + residue)) =
      fun _ => 0 := by
    funext point
    unfold divisibilityIndicator
    by_cases hFirst : prime ∣
        wModulus * ((shiftedForm first).evalMod point).val + residue
    · rw [if_pos hFirst]
      by_cases hSecond : prime ∣
          wModulus * ((shiftedForm second).evalMod point).val + residue
      · exfalso
        have hFirstZero : (wModulus : ZMod prime) *
              (shiftedForm first).evalMod point + residue = 0 := by
          rw [← ZMod.natCast_eq_zero_iff] at hFirst
          push_cast at hFirst
          rw [ZMod.natCast_zmod_val] at hFirst
          exact hFirst
        have hSecondZero : (wModulus : ZMod prime) *
              (shiftedForm second).evalMod point + residue = 0 := by
          rw [← ZMod.natCast_eq_zero_iff] at hSecond
          push_cast at hSecond
          rw [ZMod.natCast_zmod_val] at hSecond
          exact hSecond
        have hEqual : (shiftedForm first).evalMod point =
            (shiftedForm second).evalMod point := by
          apply mul_left_cancel₀ hWNonzero
          exact add_right_cancel (hFirstZero.trans hSecondZero.symm)
        exact (shiftedForm_evalMod_ne_of_shift_ne hNe point) hEqual
      · rw [if_neg hSecond]
        norm_num
    · rw [if_neg hFirst]
      norm_num
  rw [hPointwise, configurationAverage_const]

theorem shifted_primeDensity_le_one_div
    {ambient terms level prime wModulus residue : ℕ}
    (hPrime : prime.Prime) (hPrimeW : ¬prime ∣ wModulus)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level terms)
    (hNonempty : (primeSelectedIndices prime assignment).Nonempty) :
    sieveConfigurationDensity hPrime.pos wModulus residue (shiftedFamily shifts)
        (primePowerAssignment prime assignment) ≤ 1 / prime := by
  obtain ⟨selected, hSelected⟩ := hNonempty
  unfold sieveConfigurationDensity simultaneousDivisibilityDensity
  calc
    configurationAverage hPrime.pos (fun point =>
        assignmentIndicator (primePowerAssignment prime assignment)
          (wTrickedFormValue wModulus residue (shiftedFamily shifts) point)) ≤
        configurationAverage hPrime.pos (fun point =>
          divisibilityIndicator prime
            (wModulus * ((shiftedFamily shifts selected).evalMod point).val + residue)) := by
      apply configurationAverage_mono
      intro point
      rw [assignmentIndicator_primePowerAssignment hPrime assignment hAssignment]
      rw [← Finset.insert_erase hSelected, Finset.prod_insert (Finset.notMem_erase _ _)]
      apply mul_le_of_le_one_right
      · exact divisibilityIndicator_nonnegative _ _
      · apply Finset.prod_le_one₀
        · intro index hIndex
          exact divisibilityIndicator_nonnegative _ _
        · intro index hIndex
          exact divisibilityIndicator_le_one _ _
    _ = 1 / prime := configurationAverage_wTricked_divisibilityIndicator
      hPrime hPrimeW (shiftedFamily shifts selected)
        (shiftedFamily_hasNonzeroLinearPartMod hPrime shifts selected)

theorem shifted_primeDensity_eq_zero_of_selected_ne
    {ambient terms level prime wModulus residue : ℕ}
    (hPrime : prime.Prime) (hPrimeW : ¬prime ∣ wModulus)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level terms)
    {first second : Fin terms}
    (hFirst : first ∈ primeSelectedIndices prime assignment)
    (hSecond : second ∈ primeSelectedIndices prime assignment)
    (hNe : ((shifts first).val : ZMod prime) ≠ (shifts second).val) :
    sieveConfigurationDensity hPrime.pos wModulus residue (shiftedFamily shifts)
        (primePowerAssignment prime assignment) = 0 := by
  have hPairAverage := configurationAverage_wTricked_shift_pair_eq_zero
    (residue := residue) hPrime hPrimeW hNe
  unfold sieveConfigurationDensity simultaneousDivisibilityDensity
  apply le_antisymm
  · calc
      configurationAverage hPrime.pos (fun point =>
          assignmentIndicator (primePowerAssignment prime assignment)
            (wTrickedFormValue wModulus residue (shiftedFamily shifts) point)) ≤
          configurationAverage hPrime.pos (fun point =>
            divisibilityIndicator prime
                (wModulus * ((shiftedFamily shifts first).evalMod point).val + residue) *
              divisibilityIndicator prime
                (wModulus * ((shiftedFamily shifts second).evalMod point).val + residue)) := by
        apply configurationAverage_mono
        intro point
        rw [assignmentIndicator_primePowerAssignment hPrime assignment hAssignment]
        by_cases hIndices : first = second
        · subst second
          exact (hNe rfl).elim
        · have hSecondErase : second ∈
            (primeSelectedIndices prime assignment).erase first := by
            simp [hSecond, Ne.symm hIndices]
          rw [← Finset.insert_erase hFirst,
            Finset.prod_insert (Finset.notMem_erase _ _)]
          rw [← Finset.insert_erase hSecondErase,
            Finset.prod_insert (Finset.notMem_erase _ _)]
          have hRemainingLeOne :
              (∏ index ∈ (primeSelectedIndices prime assignment).erase first |>.erase second,
                divisibilityIndicator prime
                  (wModulus * ((shiftedFamily shifts index).evalMod point).val + residue)) ≤ 1 := by
            apply Finset.prod_le_one₀
            · intro index hIndex
              exact divisibilityIndicator_nonnegative _ _
            · intro index hIndex
              exact divisibilityIndicator_le_one _ _
          have hFirstNonnegative := divisibilityIndicator_nonnegative prime
            (wModulus * ((shiftedFamily shifts first).evalMod point).val + residue)
          have hSecondNonnegative := divisibilityIndicator_nonnegative prime
            (wModulus * ((shiftedFamily shifts second).evalMod point).val + residue)
          simp only [wTrickedFormValue] at *
          calc
            _ = (divisibilityIndicator prime
                    (wModulus * ((shiftedFamily shifts first).evalMod point).val + residue) *
                  divisibilityIndicator prime
                    (wModulus * ((shiftedFamily shifts second).evalMod point).val + residue)) *
                (∏ index ∈ (primeSelectedIndices prime assignment).erase first |>.erase second,
                  divisibilityIndicator prime
                    (wModulus * ((shiftedFamily shifts index).evalMod point).val + residue)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hRemainingLeOne
              (mul_nonneg hFirstNonnegative hSecondNonnegative)
            _ = _ := by ring
      _ = 0 := hPairAverage
  · exact simultaneousDivisibilityDensity_nonnegative hPrime.pos _ _

lemma prime_dvd_shiftRepresentativeDifference_iff
    {ambient prime : ℕ} (first second : ZMod ambient) :
    prime ∣ Int.natAbs ((first.val : ℤ) - second.val) ↔
      (first.val : ZMod prime) = second.val := by
  rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero

def shiftRepresentativeDifference {ambient : ℕ}
    (first second : ZMod ambient) : ℕ :=
  Int.natAbs ((first.val : ℤ) - second.val)

noncomputable def shiftCollisionPrimeSupport {ambient terms : ℕ}
    (shifts : Fin terms → ZMod ambient) : Finset ℕ := by
  classical
  exact Finset.univ.biUnion fun first =>
    (Finset.univ.erase first).biUnion fun second =>
      (shiftRepresentativeDifference (shifts first) (shifts second)).primeFactors

lemma prime_mem_shiftCollisionPrimeSupport
    {ambient terms prime : ℕ} {shifts : Fin terms → ZMod ambient}
    {first second : Fin terms} (hNe : first ≠ second)
    (hPrimeFactor : prime ∈
      (shiftRepresentativeDifference (shifts first) (shifts second)).primeFactors) :
    prime ∈ shiftCollisionPrimeSupport shifts := by
  classical
  rw [shiftCollisionPrimeSupport, Finset.mem_biUnion]
  refine ⟨first, Finset.mem_univ _, ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨second, Finset.mem_erase.mpr ⟨Ne.symm hNe, Finset.mem_univ _⟩,
    hPrimeFactor⟩

theorem shifted_collisionPrime_dvd_pairDifference
    {ambient terms level prime wModulus residue : ℕ}
    (hPrime : prime.Prime) (hPrimeW : ¬prime ∣ wModulus)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level terms)
    (hTwo : 2 ≤ (primeSelectedIndices prime assignment).card)
    (hDensity : sieveConfigurationDensity hPrime.pos wModulus residue
      (shiftedFamily shifts) (primePowerAssignment prime assignment) ≠ 0) :
    ∃ first ∈ primeSelectedIndices prime assignment,
      ∃ second ∈ primeSelectedIndices prime assignment,
        first ≠ second ∧
          prime ∣ Int.natAbs (((shifts first).val : ℤ) - (shifts second).val) := by
  have hOne : 1 < (primeSelectedIndices prime assignment).card := by omega
  obtain ⟨first, hFirst, second, hSecond, hNe⟩ := Finset.one_lt_card.mp hOne
  refine ⟨first, hFirst, second, hSecond, hNe, ?_⟩
  rw [prime_dvd_shiftRepresentativeDifference_iff]
  by_contra hShift
  exact hDensity (shifted_primeDensity_eq_zero_of_selected_ne
    hPrime hPrimeW shifts assignment hAssignment hFirst hSecond hShift)

theorem shifted_collisionPrime_eq_or_mem_support
    {ambient terms level prime wModulus residue : ℕ}
    (hAmbient : 0 < ambient)
    (hPrime : prime.Prime) (hPrimeW : ¬prime ∣ wModulus)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level terms)
    (hTwo : 2 ≤ (primeSelectedIndices prime assignment).card)
    (hDensity : sieveConfigurationDensity hPrime.pos wModulus residue
      (shiftedFamily shifts) (primePowerAssignment prime assignment) ≠ 0) :
    ∃ first ∈ primeSelectedIndices prime assignment,
      ∃ second ∈ primeSelectedIndices prime assignment,
        first ≠ second ∧
          (shifts first = shifts second ∨ prime ∈ shiftCollisionPrimeSupport shifts) := by
  obtain ⟨first, hFirst, second, hSecond, hNe, hPrimeDifference⟩ :=
    shifted_collisionPrime_dvd_pairDifference hPrime hPrimeW shifts assignment
      hAssignment hTwo hDensity
  refine ⟨first, hFirst, second, hSecond, hNe, ?_⟩
  by_cases hShift : shifts first = shifts second
  · exact Or.inl hShift
  · right
    apply prime_mem_shiftCollisionPrimeSupport hNe
    apply hPrime.mem_primeFactors hPrimeDifference
    rw [Int.natAbs_ne_zero, sub_ne_zero]
    letI : NeZero ambient := ⟨hAmbient.ne'⟩
    intro hValues
    have hValuesNat : (shifts first).val = (shifts second).val := by
      exact_mod_cast hValues
    exact hShift (ZMod.val_injective ambient hValuesNat)

end Submission.SieveShiftedFamilyLocal
