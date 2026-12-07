import Submission.SieveProgressionDifferences

namespace Submission.SieveProgressionOrientation

open Submission.SieveProgressionDifferences

noncomputable def commonRepresentativeDifference
    {modulus : ℕ} (start step : ZMod modulus) : ℤ :=
  progressionRepresentative start step 1 - progressionRepresentative start step 0

lemma commonRepresentativeDifference_ne_zero
    {modulus : ℕ} (hModulus : 0 < modulus)
    (start step : ZMod modulus) (hStep : step ≠ 0) :
    commonRepresentativeDifference start step ≠ 0 := by
  intro hZero
  have hCast := consecutive_progressionRepresentative_sub_cast
    hModulus start step 0
  have hDifferenceCast :
      (commonRepresentativeDifference start step : ZMod modulus) = step := by
    dsimp only [commonRepresentativeDifference]
    push_cast
    simpa only [Int.cast_natCast] using hCast
  apply hStep
  rw [← hDifferenceCast, hZero]
  simp

lemma progressionRepresentative_eq_affine
    {length modulus : ℕ} (hLength : 2 ≤ length) (hModulus : 0 < modulus)
    (start step : ZMod modulus) {base width : ℕ}
    (hShort : 2 * width ≤ modulus)
    (hInterval : ∀ index : Fin length,
      base ≤ progressionRepresentative start step index.val ∧
        progressionRepresentative start step index.val < base + width) :
    ∀ {index : ℕ}, index < length →
      (progressionRepresentative start step index : ℤ) =
        progressionRepresentative start step 0 +
          (index : ℤ) * commonRepresentativeDifference start step := by
  have hDifference : ∀ {first second : ℕ},
      first + 1 < length → second + 1 < length →
        ((progressionRepresentative start step (first + 1) : ℕ) : ℤ) -
            progressionRepresentative start step first =
          ((progressionRepresentative start step (second + 1) : ℕ) : ℤ) -
            progressionRepresentative start step second :=
    consecutive_progressionRepresentative_sub_eq
      hModulus start step hShort hInterval
  intro index hIndex
  induction index with
  | zero => simp
  | succ index induction =>
      have hIndexCurrent : index < length := by omega
      have hStepDifference := hDifference
        (first := index) (second := 0) (by omega) (by omega)
      have hInduction := induction hIndexCurrent
      calc
        (progressionRepresentative start step (index + 1) : ℤ) =
            progressionRepresentative start step index +
              commonRepresentativeDifference start step := by
          dsimp only [commonRepresentativeDifference]
          linarith [hStepDifference]
        _ = (progressionRepresentative start step 0 +
              (index : ℤ) * commonRepresentativeDifference start step) +
              commonRepresentativeDifference start step := by rw [hInduction]
        _ = progressionRepresentative start step 0 +
            ((index + 1 : ℕ) : ℤ) *
              commonRepresentativeDifference start step := by
          push_cast
          ring

theorem exists_positive_naturalProgression_reindex
    {length modulus : ℕ} (hLength : 2 ≤ length) (hModulus : 0 < modulus)
    (start step : ZMod modulus) (hStep : step ≠ 0)
    {base width : ℕ} (hShort : 2 * width ≤ modulus)
    (hInterval : ∀ index : Fin length,
      base ≤ progressionRepresentative start step index.val ∧
        progressionRepresentative start step index.val < base + width) :
    ∃ first difference : ℕ,
      1 ≤ difference ∧
        ∀ index : ℕ, index < length →
          ∃ original : ℕ, original < length ∧
            progressionRepresentative start step original =
              first + difference * index := by
  let signedDifference := commonRepresentativeDifference start step
  have hSignedDifference : ∀ {index : ℕ}, index < length →
      (progressionRepresentative start step index : ℤ) =
        progressionRepresentative start step 0 +
          (index : ℤ) * commonRepresentativeDifference start step :=
    progressionRepresentative_eq_affine
      hLength hModulus start step hShort hInterval
  have hSignedDifferenceNonzero : signedDifference ≠ 0 :=
    commonRepresentativeDifference_ne_zero hModulus start step hStep
  rcases lt_or_gt_of_ne hSignedDifferenceNonzero with hNegative | hPositive
  · let difference := (-signedDifference).toNat
    let first := progressionRepresentative start step (length - 1)
    have hDifferenceCast : (difference : ℤ) = -signedDifference := by
      exact Int.toNat_of_nonneg (by linarith)
    have hDifferencePositive : 1 ≤ difference := by
      have : (0 : ℤ) < difference := by simpa only [hDifferenceCast] using neg_pos.mpr hNegative
      exact_mod_cast this
    refine ⟨first, difference, hDifferencePositive, ?_⟩
    intro index hIndex
    let original := length - 1 - index
    have hOriginal : original < length := by
      dsimp only [original]
      omega
    refine ⟨original, hOriginal, ?_⟩
    have hOriginalFormula := hSignedDifference hOriginal
    have hLastFormula := hSignedDifference (show length - 1 < length by omega)
    have hIndexSum : original + index = length - 1 := by
      dsimp only [original]
      omega
    have hIndexSumCast : (original : ℤ) + index = (length - 1 : ℕ) := by
      exact_mod_cast hIndexSum
    have hIntegerEquality :
        (progressionRepresentative start step original : ℤ) =
          progressionRepresentative start step (length - 1) +
            (difference : ℤ) * index := by
      rw [hOriginalFormula, hLastFormula, hDifferenceCast]
      linear_combination signedDifference * hIndexSumCast
    exact Int.ofNat_inj.mp (by
      push_cast
      simpa only [first, Nat.cast_add, Nat.cast_mul] using hIntegerEquality)
  · let difference := signedDifference.toNat
    let first := progressionRepresentative start step 0
    have hDifferenceCast : (difference : ℤ) = signedDifference :=
      Int.toNat_of_nonneg hPositive.le
    have hDifferencePositive : 1 ≤ difference := by
      have : (0 : ℤ) < difference := by simpa only [hDifferenceCast] using hPositive
      exact_mod_cast this
    refine ⟨first, difference, hDifferencePositive, ?_⟩
    intro index hIndex
    refine ⟨index, hIndex, ?_⟩
    have hFormula := hSignedDifference hIndex
    exact Int.ofNat_inj.mp (by
      push_cast
      rw [hFormula, hDifferenceCast]
      dsimp only [first]
      ring)

end Submission.SieveProgressionOrientation
