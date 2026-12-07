import Submission.SieveLocalPrime

open scoped BigOperators

namespace Submission.SieveHyperplane

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.SieveCanonical
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveLocalPrime
open Submission.SievePrimewise

lemma zmodAverage_affine_zero_indicator
    {prime : ℕ} (hPrime : prime.Prime) (slope constant : ZMod prime)
    (hSlope : slope ≠ 0) :
    zmodAverage hPrime.pos (fun value =>
        if slope * value + constant = 0 then 1 else 0) =
      1 / prime := by
  letI : Fact prime.Prime := ⟨hPrime⟩
  let shift := slope⁻¹ * constant
  let zeroIndicator : ZMod prime → ℝ := fun value => if value = 0 then 1 else 0
  have hAffine (value : ZMod prime) :
      slope * value + constant = slope * (value + shift) := by
    dsimp [shift]
    field_simp
  calc
    zmodAverage hPrime.pos (fun value =>
        if slope * value + constant = 0 then 1 else 0) =
        zmodAverage hPrime.pos (fun value => zeroIndicator (slope * (value + shift))) := by
      congr 1
      funext value
      simp only [zeroIndicator, hAffine]
    _ = zmodAverage hPrime.pos (fun value => zeroIndicator (slope * value)) :=
      zmodAverage_translate hPrime.pos shift (fun value => zeroIndicator (slope * value))
    _ = zmodAverage hPrime.pos zeroIndicator :=
      zmodAverage_nonzero_scale hPrime.pos slope hSlope zeroIndicator
    _ = 1 / prime := zmodAverage_singleton_indicator hPrime.pos 0

lemma evalMod_insertNth
    {arity modulus : ℕ} (form : AffineForm (arity + 1))
    (coordinate : Fin (arity + 1)) (value : ZMod modulus)
    (remaining : Fin arity → ZMod modulus) :
    form.evalMod (coordinate.insertNth value remaining) =
      (form.coefficient coordinate : ZMod modulus) * value +
        (form.constant + ∑ index,
          (form.coefficient (coordinate.succAbove index) : ZMod modulus) *
            remaining index) := by
  unfold AffineForm.evalMod
  rw [Fin.sum_univ_succAbove _ coordinate]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

theorem configurationAverage_wTricked_divisibilityIndicator
    {arity prime wModulus residue : ℕ} (hPrime : prime.Prime)
    (hPrimeW : ¬prime ∣ wModulus)
    (form : AffineForm arity) (hNonzero : form.HasNonzeroLinearPartMod (N := prime)) :
    configurationAverage hPrime.pos (fun point =>
        divisibilityIndicator prime
          (wModulus * (form.evalMod point).val + residue)) =
      1 / prime := by
  letI : Fact prime.Prime := ⟨hPrime⟩
  obtain ⟨coordinate, hCoordinate⟩ := hNonzero
  cases arity with
  | zero => exact Fin.elim0 coordinate
  | succ remainingArity =>
      let split :
          (Fin (remainingArity + 1) → ZMod prime) ≃
            (Fin remainingArity → ZMod prime) × ZMod prime :=
        (Fin.insertNthEquiv (fun _ : Fin (remainingArity + 1) => ZMod prime)
          coordinate).symm.trans (Equiv.prodComm _ _)
      let fiberFunction (remaining : Fin remainingArity → ZMod prime)
          (value : ZMod prime) : ℝ :=
        divisibilityIndicator prime
          (wModulus * (form.evalMod (coordinate.insertNth value remaining)).val + residue)
      have hSplitFunction :
          (fun point : Fin (remainingArity + 1) → ZMod prime =>
            divisibilityIndicator prime
              (wModulus * (form.evalMod point).val + residue)) =
          fun point => fiberFunction (split point).1 (split point).2 := by
        funext point
        change divisibilityIndicator prime
            (wModulus * (form.evalMod point).val + residue) =
          divisibilityIndicator prime
            (wModulus *
              (form.evalMod
                (coordinate.insertNth (split point).2 (split point).1)).val + residue)
        congr 2
        congr 1
        exact congrArg (fun configuration => (form.evalMod configuration).val)
          (split.symm_apply_apply point).symm
      have hWNonzero : (wModulus : ZMod prime) ≠ 0 := by
        intro hZero
        exact hPrimeW ((ZMod.natCast_eq_zero_iff wModulus prime).mp hZero)
      have hSlope :
          (wModulus : ZMod prime) * (form.coefficient coordinate : ZMod prime) ≠ 0 :=
        mul_ne_zero hWNonzero hCoordinate
      have hFiber (remaining : Fin remainingArity → ZMod prime) :
          typeAverage (Fintype.card_pos : 0 < Fintype.card (ZMod prime))
              (fiberFunction remaining) = 1 / prime := by
        change zmodAverage hPrime.pos (fiberFunction remaining) = 1 / prime
        have hPointwise : fiberFunction remaining = fun value =>
            if ((wModulus : ZMod prime) *
                  (form.coefficient coordinate : ZMod prime)) * value +
                ((wModulus : ZMod prime) *
                    (form.constant + ∑ index,
                      (form.coefficient (coordinate.succAbove index) : ZMod prime) *
                        remaining index) + residue) = 0 then 1 else 0 := by
          funext value
          unfold fiberFunction divisibilityIndicator
          congr 1
          apply propext
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast
          rw [ZMod.natCast_zmod_val, evalMod_insertNth]
          ring_nf
        rw [hPointwise]
        exact zmodAverage_affine_zero_indicator hPrime _ _ hSlope
      rw [hSplitFunction]
      rw [configurationAverage_fubini hPrime.pos Fintype.card_pos Fintype.card_pos
        split fiberFunction]
      simp_rw [hFiber]
      exact typeAverage_const Fintype.card_pos _

theorem primeDensity_le_one_div_of_not_dvd_wModulus
    {arity forms level prime wModulus residue : ℕ}
    (hPrime : prime.Prime) (hPrimeW : ¬prime ∣ wModulus)
    (family : Fin forms → AffineForm arity)
    (hFamily : AffineForm.AdmissibleFamilyMod (N := prime) family)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (hNonempty : (primeSelectedIndices prime assignment).Nonempty) :
    sieveConfigurationDensity hPrime.pos wModulus residue family
        (primePowerAssignment prime assignment) ≤ 1 / prime := by
  obtain ⟨selected, hSelected⟩ := hNonempty
  unfold sieveConfigurationDensity simultaneousDivisibilityDensity
  calc
    configurationAverage hPrime.pos (fun point =>
        assignmentIndicator (primePowerAssignment prime assignment)
          (wTrickedFormValue wModulus residue family point)) ≤
        configurationAverage hPrime.pos (fun point =>
          divisibilityIndicator prime
            (wModulus * ((family selected).evalMod point).val + residue)) := by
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
      hPrime hPrimeW (family selected) (hFamily.1 selected)

end Submission.SieveHyperplane
