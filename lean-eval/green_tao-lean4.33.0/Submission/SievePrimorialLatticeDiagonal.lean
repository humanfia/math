import Submission.SievePrimorialLatticePolynomial

open scoped BigOperators Topology

namespace Submission.SievePrimorialLatticeDiagonal

open Filter Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.SieveCellAssembly
open Submission.SieveExpansion
open Submission.SieveMajorant
open Submission.SieveExceptionalPrime
open Submission.SievePrimorialBudgetAdmissibility
open Submission.SievePrimorialLatticePolynomial
open Submission.SievePrimorialLinearForms
open Submission.SievePrimorialPatternMain
open Submission.SieveSignedPattern
open Submission.SieveSignedPrimeOuter

theorem tendsto_sieveLevel_atTop
    {exponent : ℝ} (hExponent : 0 < exponent) :
    Tendsto (sieveLevel exponent) atTop atTop := by
  unfold sieveLevel
  exact tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop hExponent).comp tendsto_natCast_atTop_atTop)

theorem tendsto_primorialConfigurationLatticePolynomial_sieveLevel_zero
    (arity forms coefficientBound : ℕ) {exponent : ℝ}
    (hSmall : exponent * (6 * forms : ℕ) < 1) :
    Tendsto (fun ambient : ℕ =>
      primorialConfigurationLatticePolynomialConstant
          arity forms coefficientBound *
        (sieveLevel exponent ambient : ℝ) ^ (6 * forms) / ambient)
      atTop (𝓝 0) := by
  let gap : ℝ := 1 - exponent * (6 * forms : ℕ)
  have hGap : 0 < gap := by
    dsimp [gap]
    linarith
  have hUpper : ∀ᶠ ambient : ℕ in atTop,
      primorialConfigurationLatticePolynomialConstant
            arity forms coefficientBound *
          (sieveLevel exponent ambient : ℝ) ^ (6 * forms) / ambient ≤
        primorialConfigurationLatticePolynomialConstant
            arity forms coefficientBound *
          (ambient : ℝ) ^ (-gap) := by
    filter_upwards [eventually_ge_atTop 1] with ambient hAmbient
    have hAmbientPositive : (0 : ℝ) < ambient := by
      exact_mod_cast (show 0 < ambient by omega)
    have hLevel : (sieveLevel exponent ambient : ℝ) ≤
        (ambient : ℝ) ^ exponent := by
      unfold sieveLevel
      exact Nat.floor_le (Real.rpow_nonneg hAmbientPositive.le exponent)
    have hPow : (sieveLevel exponent ambient : ℝ) ^ (6 * forms) ≤
        ((ambient : ℝ) ^ exponent) ^ (6 * forms) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hLevel _
    calc
      primorialConfigurationLatticePolynomialConstant
              arity forms coefficientBound *
            (sieveLevel exponent ambient : ℝ) ^ (6 * forms) / ambient ≤
          primorialConfigurationLatticePolynomialConstant
              arity forms coefficientBound *
            ((ambient : ℝ) ^ exponent) ^ (6 * forms) / ambient :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPow
            (primorialConfigurationLatticePolynomialConstant_nonnegative
              arity forms coefficientBound))
          (Nat.cast_nonneg ambient)
      _ = primorialConfigurationLatticePolynomialConstant
              arity forms coefficientBound *
            (ambient : ℝ) ^ (-gap) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hAmbientPositive.le]
        rw [div_eq_mul_inv, ← Real.rpow_neg_one]
        rw [mul_assoc, ← Real.rpow_add hAmbientPositive]
        congr 2
        dsimp [gap]
        push_cast
        ring
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop 1] with ambient hAmbient
    exact div_nonneg
      (mul_nonneg
        (primorialConfigurationLatticePolynomialConstant_nonnegative
          arity forms coefficientBound)
        (pow_nonneg (Nat.cast_nonneg _) _))
      (Nat.cast_nonneg _)
  · exact hUpper
  · simpa using
      ((tendsto_rpow_neg_atTop hGap).comp
        tendsto_natCast_atTop_atTop).const_mul
          (primorialConfigurationLatticePolynomialConstant
            arity forms coefficientBound)

theorem tendsto_primorialNormalizedConfigurationLatticeErrorBound_sieveLevel_zero
    (cutoff arity forms coefficientBound : ℕ) {exponent : ℝ}
    (hExponent : 0 < exponent)
    (hSmall : exponent * (6 * forms : ℕ) < 1) :
    Tendsto (fun ambient : ℕ =>
      primorialNormalizedConfigurationLatticeErrorBound cutoff
        (sieveLevel exponent ambient) arity forms coefficientBound ambient)
      atTop (𝓝 0) := by
  have hLevel : ∀ᶠ ambient : ℕ in atTop,
      3 ≤ sieveLevel exponent ambient :=
    (tendsto_sieveLevel_atTop hExponent).eventually_ge_atTop 3
  have hPositive : ∀ᶠ ambient : ℕ in atTop, 0 < ambient :=
    eventually_gt_atTop 0
  have hUpper : ∀ᶠ ambient : ℕ in atTop,
      primorialNormalizedConfigurationLatticeErrorBound cutoff
          (sieveLevel exponent ambient) arity forms coefficientBound ambient ≤
        primorialConfigurationLatticePolynomialConstant
            arity forms coefficientBound *
          (sieveLevel exponent ambient : ℝ) ^ (6 * forms) / ambient := by
    filter_upwards [hLevel, hPositive] with ambient hLevel hAmbient
    exact primorialNormalizedConfigurationLatticeErrorBound_le_polynomial
      hLevel hAmbient
  apply squeeze_zero'
  · filter_upwards [hLevel, hPositive] with ambient hLevel hAmbient
    unfold primorialNormalizedConfigurationLatticeErrorBound
    exact mul_nonneg
      (pow_nonneg
        (Submission.SieveConditionedFactorBound.majorantNormalizer_nonnegative
          hLevel (primorial_pos cutoff)) forms)
      (by positivity)
  · exact hUpper
  · exact tendsto_primorialConfigurationLatticePolynomial_sieveLevel_zero
      arity forms coefficientBound hSmall

theorem eventually_primorialEnvelopingMajorant_sieveLevel_configurationAverage_abs_sub_one_lt
    (arity forms coefficientBound : ℕ) {exponent tolerance : ℝ}
    (hExponent : 0 < exponent)
    (hSmall : exponent * (6 * forms : ℕ) < 1)
    (hTolerance : 0 < tolerance) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ᶠ ambient : ℕ in atTop,
        ∀ {residue : ℕ} (hAmbientPositive : 0 < ambient),
          0 < residue →
          ∀ family : Fin forms → AffineForm arity,
            AffineForm.FamilyCoefficientsBounded coefficientBound family →
            AffineForm.AdmissibleFamilyMod (N := ambient) family →
            residue.Coprime (primorial cutoff) →
            |configurationAverage hAmbientPositive
                (fun point : Fin arity → ZMod ambient =>
                  ∏ index, envelopingMajorant (primorial cutoff) residue
                    (sieveLevel exponent ambient)
                      ((family index).evalMod point)) - 1| < tolerance := by
  have hHalf : 0 < tolerance / 2 := by linarith
  filter_upwards
      [eventually_primorialNormalizedSignedFixedPatternMainTerm_abs_sub_one_lt
        forms hHalf,
        eventually_ge_atTop (coefficientExceptionalPrimeBound coefficientBound)]
    with cutoff hPatternLevel hCutoff
  have hPatternAmbient :=
    (tendsto_sieveLevel_atTop hExponent).eventually hPatternLevel
  have hLattice : ∀ᶠ ambient : ℕ in atTop,
      primorialNormalizedConfigurationLatticeErrorBound cutoff
          (sieveLevel exponent ambient) arity forms coefficientBound ambient <
        tolerance / 2 :=
    (tendsto_order.mp
      (tendsto_primorialNormalizedConfigurationLatticeErrorBound_sieveLevel_zero
        cutoff arity forms coefficientBound hExponent hSmall)).2
          (tolerance / 2) hHalf
  have hLevel : ∀ᶠ ambient : ℕ in atTop,
      3 ≤ sieveLevel exponent ambient :=
    (tendsto_sieveLevel_atTop hExponent).eventually_ge_atTop 3
  filter_upwards [hPatternAmbient, hLattice, hLevel] with
    ambient hPattern hLattice hLevel
  intro residue hAmbientPositive hResiduePositive family hBounded
    hAmbientAdmissible hResidue
  have hPrimeFamily : ∀ prime ∈
      assignmentPrimeRange (sieveLevel exponent ambient) forms,
      (primorial cutoff).Coprime prime →
        AffineForm.AdmissibleFamilyMod (N := prime) family :=
    fun prime hPrime hCoprime =>
      admissibleFamilyMod_of_mem_assignmentPrimeRange_coprime_primorial
        hCutoff family hBounded hAmbientAdmissible hPrime hCoprime
  have hPatternMain := hPattern hAmbientPositive family hBounded
    hResidue hPrimeFamily
  have hAverageMain :=
    normalized_envelopingMajorant_configurationAverage_sub_fixedPatternMain_le
      (cutoff := cutoff) hLevel hAmbientPositive hResiduePositive family hBounded
  let average := configurationAverage hAmbientPositive
    (fun point : Fin arity → ZMod ambient =>
      ∏ index, envelopingMajorant (primorial cutoff) residue
        (sieveLevel exponent ambient) ((family index).evalMod point))
  let main := majorantNormalizer (primorial cutoff)
      (sieveLevel exponent ambient) ^ forms *
    signedFixedPatternMainTerm (sieveLevel exponent ambient) ambient
      coefficientBound (primorial cutoff) residue hAmbientPositive family
  change |average - 1| < tolerance
  change |main - 1| < tolerance / 2 at hPatternMain
  change |average - main| ≤
    primorialNormalizedConfigurationLatticeErrorBound cutoff
      (sieveLevel exponent ambient) arity forms coefficientBound ambient at hAverageMain
  calc
    |average - 1| = |(average - main) + (main - 1)| := by ring_nf
    _ ≤ |average - main| + |main - 1| := abs_add_le _ _
    _ < tolerance / 2 + tolerance / 2 :=
      add_lt_add (hAverageMain.trans_lt hLattice) hPatternMain
    _ = tolerance := by ring

end Submission.SievePrimorialLatticeDiagonal
