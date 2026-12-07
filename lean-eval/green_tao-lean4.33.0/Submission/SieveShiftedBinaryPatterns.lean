import Submission.SieveShiftedPatternCorrelation

open scoped BigOperators

namespace Submission.SieveShiftedBinaryPatterns

open Finset
open Submission.LinearForms
open Submission.SieveShiftedFamilyLocal
open Submission.SieveSignedPattern
open Submission.SieveWrap
open Submission.SieveWrapCells

noncomputable def shiftedWrapPatternSupport (terms : ℕ) :
    Finset (Fin terms → ℤ) :=
  Fintype.piFinset fun _ => {0, 1}

lemma shiftedForm_affineWrapQuotient_eq_zero_or_one
    {ambient : ℕ} (hAmbient : 0 < ambient) (shift : ZMod ambient)
    (point : Fin 1 → ZMod ambient) :
    affineWrapQuotient ambient (shiftedForm shift) point = 0 ∨
      affineWrapQuotient ambient (shiftedForm shift) point = 1 := by
  letI : NeZero ambient := ⟨hAmbient.ne'⟩
  have hShift : shift.val < ambient := shift.val_lt
  have hPoint : (point 0).val < ambient := (point 0).val_lt
  have hNumeratorNonnegative :
      (0 : ℤ) ≤ (shift.val : ℤ) + (point 0).val := by positivity
  have hAmbientNonnegative : (0 : ℤ) ≤ ambient := by positivity
  have hAmbientPositive : (0 : ℤ) < ambient := by exact_mod_cast hAmbient
  have hNumeratorLt :
      (shift.val : ℤ) + (point 0).val < 2 * (ambient : ℤ) := by
    exact_mod_cast (show shift.val + (point 0).val < 2 * ambient by omega)
  have hQuotientNonnegative :
      0 ≤ ((shift.val : ℤ) + (point 0).val) / ambient :=
    Int.ediv_nonneg hNumeratorNonnegative hAmbientNonnegative
  have hQuotientLt :
      ((shift.val : ℤ) + (point 0).val) / ambient < 2 :=
    Int.ediv_lt_of_lt_mul hAmbientPositive hNumeratorLt
  have hValue : affineWrapQuotient ambient (shiftedForm shift) point =
      ((shift.val : ℤ) + (point 0).val) / ambient := by
    unfold affineWrapQuotient affineRepresentativeValue AffineForm.evalInt shiftedForm
    simp
  rw [hValue]
  omega

theorem shiftedWrapPatternSupport_card (terms : ℕ) :
    (shiftedWrapPatternSupport terms).card = 2 ^ terms := by
  rw [shiftedWrapPatternSupport, Fintype.card_piFinset_const]
  simp

theorem shiftedWrapPattern_mem_support
    {ambient terms : ℕ} (hAmbient : 0 < ambient)
    (shifts : Fin terms → ZMod ambient) (point : Fin 1 → ZMod ambient) :
    affineWrapPattern (shiftedFamily shifts) point ∈
      shiftedWrapPatternSupport terms := by
  rw [shiftedWrapPatternSupport, Fintype.mem_piFinset]
  intro index
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact shiftedForm_affineWrapQuotient_eq_zero_or_one
    hAmbient (shifts index) point

theorem affineWrapCell_shiftedFamily_eq_empty_of_not_mem_binary
    {ambient terms : ℕ} (hAmbient : 0 < ambient)
    (shifts : Fin terms → ZMod ambient) (pattern : Fin terms → ℤ)
    (hPattern : pattern ∉ shiftedWrapPatternSupport terms) :
    affineWrapCell hAmbient (shiftedFamily shifts) pattern = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  intro hNonempty
  obtain ⟨point, hPoint⟩ := hNonempty
  apply hPattern
  have hRealized := shiftedWrapPattern_mem_support hAmbient shifts point
  rw [(mem_affineWrapCell hAmbient (shiftedFamily shifts) pattern point).mp hPoint]
    at hRealized
  exact hRealized

lemma fixedPatternWeight_shiftedFamily_eq_zero_of_not_mem_binary
    {ambient terms : ℕ} (hAmbient : 0 < ambient)
    (shifts : Fin terms → ZMod ambient) (pattern : Fin terms → ℤ)
    (hPattern : pattern ∉ shiftedWrapPatternSupport terms) :
    fixedPatternWeight hAmbient (shiftedFamily shifts) pattern = 0 := by
  unfold fixedPatternWeight
  rw [affineWrapCell_shiftedFamily_eq_empty_of_not_mem_binary
    hAmbient shifts pattern hPattern]
  simp

end Submission.SieveShiftedBinaryPatterns
