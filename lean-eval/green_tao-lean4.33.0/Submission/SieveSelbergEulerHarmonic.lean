import Submission.SieveSelbergEulerMass

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta BigOperators

namespace Submission.SieveSelbergEulerHarmonic

open Finset
open Submission.SieveSelbergEulerModel
open Submission.SieveSelbergEulerConvolution

noncomputable def reciprocalEulerCorrectionHarmonicSum
    (level wModulus : ℕ) : ℝ :=
  ∑ divisor ∈ Icc 1 level,
    reciprocalEulerCorrection wModulus divisor *
      (harmonic (level / divisor) : ℝ)

lemma reciprocalTotientCoefficientSum_eq_harmonicSum
    (level wModulus : ℕ) :
    (∑ value ∈ Icc 1 level,
        reciprocalTotientCoefficient wModulus value) =
      reciprocalEulerCorrectionHarmonicSum level wModulus := by
  let leftSupport :=
    (Icc 1 level).sigma fun value => value.divisorsAntidiagonal
  let rightSupport :=
    (Icc 1 level).sigma fun divisor => Icc 1 (level / divisor)
  let toRight :
      (Sigma fun _ : ℕ => ℕ × ℕ) → (Sigma fun _ : ℕ => ℕ) :=
    fun entry => ⟨entry.2.2, entry.2.1⟩
  let toLeft :
      (Sigma fun _ : ℕ => ℕ) → (Sigma fun _ : ℕ => ℕ × ℕ) :=
    fun entry => ⟨entry.2 * entry.1, (entry.2, entry.1)⟩
  calc
    (∑ value ∈ Icc 1 level,
        reciprocalTotientCoefficient wModulus value) =
      ∑ value ∈ Icc 1 level,
        ∑ pair ∈ value.divisorsAntidiagonal,
          reciprocalScale
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ) pair.1 *
            reciprocalEulerCorrection wModulus pair.2 := by
      apply Finset.sum_congr rfl
      intro value hValue
      rw [← reciprocalScale_zeta_mul_correction wModulus,
        ArithmeticFunction.mul_apply]
    _ = ∑ entry ∈ leftSupport,
        reciprocalScale
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ) entry.2.1 *
          reciprocalEulerCorrection wModulus entry.2.2 := by
      exact Finset.sum_sigma' (Icc 1 level)
        (fun value => value.divisorsAntidiagonal)
        (fun value pair =>
          reciprocalScale
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ) pair.1 *
            reciprocalEulerCorrection wModulus pair.2)
    _ = ∑ entry ∈ rightSupport,
        reciprocalEulerCorrection wModulus entry.1 *
          (entry.2 : ℝ)⁻¹ := by
      apply Finset.sum_nbij' toRight toLeft
      · intro entry hEntry
        rw [Finset.mem_sigma] at hEntry ⊢
        have hValue := mem_Icc.mp hEntry.1
        have hPair := Nat.mem_divisorsAntidiagonal.mp hEntry.2
        have hProductNonzero : entry.2.1 * entry.2.2 ≠ 0 := by
          rw [hPair.1]
          exact hPair.2
        have hFirstPositive : 0 < entry.2.1 := by
          exact Nat.pos_of_ne_zero
            (left_ne_zero_of_mul hProductNonzero)
        have hSecondPositive : 0 < entry.2.2 := by
          exact Nat.pos_of_ne_zero
            (right_ne_zero_of_mul hProductNonzero)
        constructor
        · exact mem_Icc.mpr
            ⟨hSecondPositive,
              (Nat.le_mul_of_pos_left _ hFirstPositive).trans
                (hPair.1.le.trans hValue.2)⟩
        · exact mem_Icc.mpr
            ⟨hFirstPositive,
              (Nat.le_div_iff_mul_le hSecondPositive).mpr
                (hPair.1.le.trans hValue.2)⟩
      · intro entry hEntry
        rw [Finset.mem_sigma] at hEntry ⊢
        have hDivisor := mem_Icc.mp hEntry.1
        have hMultiplier := mem_Icc.mp hEntry.2
        have hProductPositive : 0 < entry.2 * entry.1 :=
          Nat.mul_pos hMultiplier.1 hDivisor.1
        constructor
        · exact mem_Icc.mpr
            ⟨hProductPositive,
              (Nat.le_div_iff_mul_le hDivisor.1).mp hMultiplier.2⟩
        · exact Nat.mem_divisorsAntidiagonal.mpr
            ⟨rfl, hProductPositive.ne'⟩
      · intro entry hEntry
        rcases entry with ⟨value, pair⟩
        rcases pair with ⟨first, second⟩
        simp only [toRight, toLeft]
        have hPair := Nat.mem_divisorsAntidiagonal.mp
          (Finset.mem_sigma.mp hEntry).2
        exact Sigma.ext hPair.1 (heq_of_eq rfl)
      · intro entry hEntry
        rcases entry with ⟨divisor, multiplier⟩
        rfl
      · intro entry hEntry
        have hPair := Nat.mem_divisorsAntidiagonal.mp
          (Finset.mem_sigma.mp hEntry).2
        have hProductNonzero : entry.2.1 * entry.2.2 ≠ 0 := by
          rw [hPair.1]
          exact hPair.2
        have hFirstNonzero := left_ne_zero_of_mul hProductNonzero
        simp only [toRight]
        rw [reciprocalScale_apply]
        simp only [ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply_ne hFirstNonzero, Nat.cast_one,
          one_div, mul_comm]
    _ = ∑ divisor ∈ Icc 1 level,
        ∑ multiplier ∈ Icc 1 (level / divisor),
          reciprocalEulerCorrection wModulus divisor *
            (multiplier : ℝ)⁻¹ := by
      exact (Finset.sum_sigma' (Icc 1 level)
        (fun divisor => Icc 1 (level / divisor))
        (fun divisor multiplier =>
          reciprocalEulerCorrection wModulus divisor *
            (multiplier : ℝ)⁻¹)).symm
    _ = reciprocalEulerCorrectionHarmonicSum level wModulus := by
      unfold reciprocalEulerCorrectionHarmonicSum
      apply Finset.sum_congr rfl
      intro divisor hDivisor
      rw [← Finset.mul_sum]
      congr 2
      have hHarmonic := harmonic_eq_sum_Icc (n := level / divisor)
      have hCast := congrArg (algebraMap ℚ ℝ) hHarmonic
      simpa using hCast.symm

theorem coprimeSquarefreeTotientReciprocalSum_eq_harmonicSum
    (level wModulus : ℕ) :
    coprimeSquarefreeTotientReciprocalSum level wModulus =
      reciprocalEulerCorrectionHarmonicSum level wModulus := by
  rw [coprimeSquarefreeTotientReciprocalSum_eq_coefficientSum,
    reciprocalTotientCoefficientSum_eq_harmonicSum]

end Submission.SieveSelbergEulerHarmonic
