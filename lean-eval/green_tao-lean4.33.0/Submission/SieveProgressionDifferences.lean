import Submission.SieveBlockPrimeFunction

open scoped BigOperators

namespace Submission.SieveProgressionDifferences

noncomputable def progressionRepresentative
    {modulus : ℕ} (start step : ZMod modulus) (index : ℕ) : ℕ :=
  (start + (index : ZMod modulus) * step).val

lemma progressionRepresentative_cast
    {modulus : ℕ} (hModulus : 0 < modulus)
    (start step : ZMod modulus) (index : ℕ) :
    (progressionRepresentative start step index : ZMod modulus) =
      start + (index : ZMod modulus) * step := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  exact ZMod.natCast_zmod_val _

lemma consecutive_progressionRepresentative_sub_cast
    {modulus : ℕ} (hModulus : 0 < modulus)
    (start step : ZMod modulus) (index : ℕ) :
    (((progressionRepresentative start step (index + 1) : ℕ) : ℤ) -
        progressionRepresentative start step index : ZMod modulus) = step := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  push_cast
  rw [progressionRepresentative_cast hModulus,
    progressionRepresentative_cast hModulus]
  push_cast
  ring

lemma int_eq_of_cast_eq_of_abs_sub_lt
    {modulus : ℕ} {first second : ℤ}
    (hCast : (first : ZMod modulus) = second)
    (hAbs : |second - first| < modulus) :
    first = second := by
  have hDvd : (modulus : ℤ) ∣ second - first :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub first second modulus).mp hCast
  have hZero : second - first = 0 :=
    Int.eq_zero_of_abs_lt_dvd hDvd (by exact_mod_cast hAbs)
  omega

lemma abs_int_sub_lt_width
    {base width first second : ℕ}
    (hFirstLower : base ≤ first) (hFirstUpper : first < base + width)
    (hSecondLower : base ≤ second) (hSecondUpper : second < base + width) :
    |(first : ℤ) - second| < width := by
  rw [abs_lt]
  constructor <;> omega

lemma abs_difference_sub_difference_lt_two_mul
    {first second width : ℤ}
    (hFirst : |first| < width) (hSecond : |second| < width) :
    |second - first| < 2 * width := by
  rw [abs_lt] at hFirst hSecond ⊢
  constructor <;> linarith

theorem consecutive_progressionRepresentative_sub_eq
    {length modulus : ℕ} (hModulus : 0 < modulus)
    (start step : ZMod modulus) {base width : ℕ}
    (hShort : 2 * width ≤ modulus)
    (hInterval : ∀ index : Fin length,
      base ≤ progressionRepresentative start step index.val ∧
        progressionRepresentative start step index.val < base + width) :
    ∀ {first second : ℕ}, first + 1 < length → second + 1 < length →
      ((progressionRepresentative start step (first + 1) : ℕ) : ℤ) -
          progressionRepresentative start step first =
        ((progressionRepresentative start step (second + 1) : ℕ) : ℤ) -
          progressionRepresentative start step second := by
  intro first second hFirst hSecond
  let firstDifference : ℤ :=
    progressionRepresentative start step (first + 1) -
      progressionRepresentative start step first
  let secondDifference : ℤ :=
    progressionRepresentative start step (second + 1) -
      progressionRepresentative start step second
  have hFirstCurrent := hInterval ⟨first, by omega⟩
  have hFirstNext := hInterval ⟨first + 1, hFirst⟩
  have hSecondCurrent := hInterval ⟨second, by omega⟩
  have hSecondNext := hInterval ⟨second + 1, hSecond⟩
  have hFirstBound : |firstDifference| < width := by
    exact abs_int_sub_lt_width hFirstNext.1 hFirstNext.2
      hFirstCurrent.1 hFirstCurrent.2
  have hSecondBound : |secondDifference| < width := by
    exact abs_int_sub_lt_width hSecondNext.1 hSecondNext.2
      hSecondCurrent.1 hSecondCurrent.2
  have hDifferenceBound : |secondDifference - firstDifference| < modulus := by
    have hTwoWidth := abs_difference_sub_difference_lt_two_mul
      (by exact_mod_cast hFirstBound) (by exact_mod_cast hSecondBound)
    exact lt_of_lt_of_le hTwoWidth (by exact_mod_cast hShort)
  have hFirstCast : (firstDifference : ZMod modulus) = step := by
    dsimp only [firstDifference]
    push_cast
    simpa only [Int.cast_natCast] using
      consecutive_progressionRepresentative_sub_cast hModulus start step first
  have hSecondCast : (secondDifference : ZMod modulus) = step := by
    dsimp only [secondDifference]
    push_cast
    simpa only [Int.cast_natCast] using
      consecutive_progressionRepresentative_sub_cast hModulus start step second
  exact int_eq_of_cast_eq_of_abs_sub_lt
    (hFirstCast.trans hSecondCast.symm) hDifferenceBound

end Submission.SieveProgressionDifferences
