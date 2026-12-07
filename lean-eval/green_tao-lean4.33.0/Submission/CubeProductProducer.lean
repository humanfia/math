import Submission.CubeProductConclusion

open scoped BigOperators

namespace Submission.CubeProductProducer

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.Transference
open Submission.DualProductExpansion
open Submission.CubeCS
open Submission.CubeProductControl
open Submission.CubeProductConclusion

lemma dualProductScale_pos (length productBudget : ℕ) :
    0 < dualProductScale length productBudget := by
  unfold dualProductScale
  omega

lemma dualProductPseudorandomErrorThreshold_nonnegative
    (length productBudget : ℕ) {targetError : ℝ} (hTarget : 0 ≤ targetError) :
    0 ≤ dualProductPseudorandomErrorThreshold length productBudget targetError := by
  unfold dualProductPseudorandomErrorThreshold
  exact le_min zero_le_one (div_nonneg (pow_nonneg hTarget _) (by positivity))

lemma dualProductPseudorandomErrorThreshold_le_one
    (length productBudget : ℕ) (targetError : ℝ) :
    dualProductPseudorandomErrorThreshold length productBudget targetError ≤ 1 := by
  exact min_le_left _ _

lemma dualProductPseudorandomErrorThreshold_le_target
    (length productBudget : ℕ) {targetError : ℝ}
    (hTarget : 0 < targetError) (hTargetOne : targetError ≤ 1) :
    dualProductPseudorandomErrorThreshold length productBudget targetError ≤ targetError := by
  have hPower : targetError ^ (2 ^ (productBudget * length)) ≤ targetError := by
    exact pow_le_of_le_one hTarget.le hTargetOne (by positivity)
  calc
    dualProductPseudorandomErrorThreshold length productBudget targetError ≤
        targetError ^ (2 ^ (productBudget * length)) /
          dualProductScale length productBudget := min_le_right _ _
    _ ≤ targetError ^ (2 ^ (productBudget * length)) := by
      exact div_le_self (pow_nonneg hTarget.le _) (by exact_mod_cast dualProductScale_pos length productBudget)
    _ ≤ targetError := hPower

lemma dualProductScale_mul_error_le_power
    (length productBudget : ℕ) {targetError pseudorandomError : ℝ}
    (hTarget : 0 ≤ targetError)
    (hError : pseudorandomError ≤
      dualProductPseudorandomErrorThreshold length productBudget targetError) :
    (dualProductScale length productBudget : ℝ) * pseudorandomError ≤
      targetError ^ (2 ^ (productBudget * length)) := by
  have hScale : (0 : ℝ) < dualProductScale length productBudget := by
    exact_mod_cast dualProductScale_pos length productBudget
  calc
    (dualProductScale length productBudget : ℝ) * pseudorandomError ≤
        dualProductScale length productBudget *
          (targetError ^ (2 ^ (productBudget * length)) /
            dualProductScale length productBudget) := by
      apply mul_le_mul_of_nonneg_left (hError.trans (min_le_right _ _)) hScale.le
    _ = targetError ^ (2 ^ (productBudget * length)) := by
      field_simp

lemma cubeRoundPrefactor_le {length terms modulus productBudget : ℕ}
    [NeZero modulus] (coordinates : Fin terms → Fin length)
    (hModulus : 0 < modulus) (hTerms : terms ≤ productBudget)
    (majorant : ZMod modulus → ℝ) {error : ℝ}
    (hPseudorandom : IsPseudorandomWithin length
      (cubeLinearFormsBudget length productBudget) error modulus hModulus majorant)
    (hError : error ≤ 1) (round : ℕ) (hRound : round < factorCount coordinates) :
    cubeRoundPrefactor coordinates majorant round ≤
      (2 : ℝ) ^ (cubeFormCountBound length productBudget + 1) := by
  rw [cubeRoundPrefactor_of_lt coordinates majorant round hRound]
  exact cubePrefactorAverage_le coordinates (by omega) hModulus hTerms majorant
    hPseudorandom hError

theorem mixedDualCorrelation_power_le {length terms modulus productBudget : ℕ}
    [NeZero modulus] (coordinates : Fin terms → Fin length)
    (hModulus : 0 < modulus) (hTermsPositive : 1 ≤ terms)
    (hTerms : terms ≤ productBudget)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (majorant : ZMod modulus → ℝ) {error : ℝ}
    (hPseudorandom : IsPseudorandomWithin length
      (cubeLinearFormsBudget length productBudget) error modulus hModulus majorant)
    (hError : error ≤ 1)
    (hFunctions : ∀ term coordinate value,
      |functions term coordinate value| ≤ majorant value + 1) :
    |configurationAverage hModulus
      (mixedDualConfiguration coordinates functions (fun value => majorant value - 1))| ^
        (2 ^ factorCount coordinates) ≤
      (localCubeScale length productBudget terms coordinates : ℝ) * error := by
  let correlation := configurationAverage hModulus
    (mixedDualConfiguration coordinates functions (fun value => majorant value - 1))
  let prefactors := cubeRoundPrefactor coordinates majorant
  let terminal := configurationAverage hModulus
    (terminalCubeConfiguration coordinates (fun value => majorant value - 1) majorant)
  have hFactorPositive := factorCount_pos hPseudorandom.two_le_length
    hTermsPositive coordinates
  have hEven : Even (2 ^ factorCount coordinates) := by
    obtain ⟨steps, hSteps⟩ := Nat.exists_eq_succ_of_ne_zero hFactorPositive.ne'
    rw [hSteps, pow_succ]
    exact ⟨2 ^ steps, by omega⟩
  have hIteration : correlation ^ (2 ^ factorCount coordinates) ≤
      repeatedSquaringPrefactor prefactors (factorCount coordinates) * terminal := by
    have hRaw := mixedDualConfiguration_cauchy_terminal coordinates hModulus functions
      (fun value => majorant value - 1) majorant hPseudorandom.majorant_nonnegative hFunctions
    rw [← repeatedSquaringPrefactor_eq_explicit] at hRaw
    simpa only [correlation, prefactors, terminal] using hRaw
  have hPrefactorNonnegative :
      0 ≤ repeatedSquaringPrefactor prefactors (factorCount coordinates) := by
    apply repeatedSquaringPrefactor_nonnegative
    exact cubeRoundPrefactor_nonnegative coordinates majorant hPseudorandom.majorant_nonnegative
  have hPrefactorBound : repeatedSquaringPrefactor prefactors (factorCount coordinates) ≤
      repeatedSquaringBound (2 ^ (cubeFormCountBound length productBudget + 1))
        (factorCount coordinates) := by
    apply repeatedSquaringPrefactor_le_bound prefactors
    · exact cubeRoundPrefactor_nonnegative coordinates majorant
        hPseudorandom.majorant_nonnegative
    · intro round hRound
      simpa only [prefactors, Nat.cast_pow, Nat.cast_ofNat] using
        cubeRoundPrefactor_le coordinates hModulus hTerms majorant hPseudorandom
          hError round hRound
  have hTerminal : |terminal| ≤
      (2 : ℝ) ^ cubeFormCountBound length productBudget * error := by
    exact terminalCubeConfiguration_average_abs_le coordinates hModulus hTerms majorant
      hPseudorandom
  rw [hEven.pow_abs]
  calc
    correlation ^ (2 ^ factorCount coordinates) ≤
        repeatedSquaringPrefactor prefactors (factorCount coordinates) * terminal := hIteration
    _ ≤ repeatedSquaringPrefactor prefactors (factorCount coordinates) * |terminal| :=
      mul_le_mul_of_nonneg_left (le_abs_self terminal) hPrefactorNonnegative
    _ ≤ (repeatedSquaringBound
          (2 ^ (cubeFormCountBound length productBudget + 1))
          (factorCount coordinates) : ℝ) * |terminal| :=
      mul_le_mul_of_nonneg_right hPrefactorBound (abs_nonneg terminal)
    _ ≤ (repeatedSquaringBound
          (2 ^ (cubeFormCountBound length productBudget + 1))
          (factorCount coordinates) : ℝ) *
        ((2 : ℝ) ^ cubeFormCountBound length productBudget * error) :=
      mul_le_mul_of_nonneg_left hTerminal (by positivity)
    _ = (localCubeScale length productBudget terms coordinates : ℝ) * error := by
      simp only [localCubeScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring

theorem mixedDualCorrelation_le {length terms modulus productBudget : ℕ}
    [NeZero modulus] (coordinates : Fin terms → Fin length)
    (hModulus : 0 < modulus) (hTermsPositive : 1 ≤ terms)
    (hTerms : terms ≤ productBudget)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (majorant : ZMod modulus → ℝ) {pseudorandomError targetError : ℝ}
    (hTarget : 0 < targetError) (hTargetOne : targetError ≤ 1)
    (hPseudorandom : IsPseudorandomWithin length
      (cubeLinearFormsBudget length productBudget) pseudorandomError modulus
        hModulus majorant)
    (hError : pseudorandomError ≤
      dualProductPseudorandomErrorThreshold length productBudget targetError)
    (hFunctions : ∀ term coordinate value,
      |functions term coordinate value| ≤ majorant value + 1) :
    |configurationAverage hModulus
      (mixedDualConfiguration coordinates functions (fun value => majorant value - 1))| ≤
        targetError := by
  let correlation := configurationAverage hModulus
    (mixedDualConfiguration coordinates functions (fun value => majorant value - 1))
  have hErrorOne : pseudorandomError ≤ 1 := hError.trans
    (dualProductPseudorandomErrorThreshold_le_one length productBudget targetError)
  have hPower := mixedDualCorrelation_power_le coordinates hModulus hTermsPositive hTerms
    functions majorant hPseudorandom hErrorOne hFunctions
  have hLocalUniform : (localCubeScale length productBudget terms coordinates : ℝ) ≤
      dualProductScale length productBudget := by
    exact_mod_cast localCubeScale_le_dualProductScale hTerms coordinates
  have hErrorNonnegative := hPseudorandom.error_nonnegative
  have hScalePower : (localCubeScale length productBudget terms coordinates : ℝ) *
      pseudorandomError ≤ targetError ^ (2 ^ (productBudget * length)) :=
    (mul_le_mul_of_nonneg_right hLocalUniform hErrorNonnegative).trans
      (dualProductScale_mul_error_le_power length productBudget hTarget.le hError)
  have hFactorBound : factorCount coordinates ≤ productBudget * length :=
    (factorCount_le length terms coordinates).trans (Nat.mul_le_mul_right length hTerms)
  have hExponentBound : 2 ^ factorCount coordinates ≤ 2 ^ (productBudget * length) :=
    Nat.pow_le_pow_right (by omega) hFactorBound
  have hTargetPowers : targetError ^ (2 ^ (productBudget * length)) ≤
      targetError ^ (2 ^ factorCount coordinates) :=
    pow_le_pow_of_le_one hTarget.le hTargetOne hExponentBound
  have hPowerFinal : |correlation| ^ (2 ^ factorCount coordinates) ≤
      targetError ^ (2 ^ factorCount coordinates) :=
    hPower.trans (hScalePower.trans hTargetPowers)
  exact (pow_le_pow_iff_left₀ (abs_nonneg correlation) hTarget.le (by positivity)).mp hPowerFinal

theorem dualProductControl_of_pseudorandomWithin
    {length productBudget modulus : ℕ} [NeZero modulus]
    (hModulus : 0 < modulus) {pseudorandomError targetError : ℝ}
    {majorant : ZMod modulus → ℝ}
    (hTarget : 0 < targetError) (hTargetOne : targetError ≤ 1)
    (hPseudorandom : IsPseudorandomWithin length
      (cubeLinearFormsBudget length productBudget) pseudorandomError modulus
        hModulus majorant)
    (hError : pseudorandomError ≤
      dualProductPseudorandomErrorThreshold length productBudget targetError) :
    DualProductControlAt length productBudget hModulus majorant targetError := by
  intro test hTest
  obtain ⟨terms, representation, hTerms⟩ :=
    IsDualProductTest.exists_signedRepresentation hPseudorandom.two_le_length
      hPseudorandom.majorant_nonnegative hTest
  by_cases hTermsZero : terms = 0
  · subst terms
    have hNormalized :
        |zmodAverage hModulus (fun value => majorant value - 1)| ≤
          pseudorandomError := by
      simpa only [zmodAverage_sub, zmodAverage_const] using hPseudorandom.normalized
    calc
      |zmodAverage hModulus (fun value => (majorant value - 1) * test value)| =
          |zmodAverage hModulus (fun value =>
            representation.sign * (majorant value - 1))| := by
        apply congrArg abs
        apply congrArg (zmodAverage hModulus)
        funext value
        have hTestValue := congrFun representation.representation value
        rw [hTestValue]
        simp only [Fintype.prod_empty, mul_one]
        ring
      _ = |representation.sign| *
          |zmodAverage hModulus (fun value => majorant value - 1)| := by
        rw [zmodAverage_smul, abs_mul]
      _ = |zmodAverage hModulus (fun value => majorant value - 1)| := by
        rw [representation.sign_abs, one_mul]
      _ ≤ pseudorandomError := hNormalized
      _ ≤ targetError := hError.trans
        (dualProductPseudorandomErrorThreshold_le_target
          length productBudget hTarget hTargetOne)
  · rw [representation.abs_correlation_eq]
    exact mixedDualCorrelation_le representation.coordinates hModulus (by omega) hTerms
      representation.functions majorant hTarget hTargetOne hPseudorandom hError
      representation.functions_bounded

end Submission.CubeProductProducer
