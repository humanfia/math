import Submission.SievePrimorialPatternMain

open scoped BigOperators Topology

namespace Submission.SievePrimorialLinearForms

open Filter Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.SieveCellAssembly
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveMajorant
open Submission.SievePrimorialPatternMain
open Submission.SieveSignedPattern
open Submission.SieveSignedPrimeOuter
open Submission.SieveWrapCells

noncomputable def primorialNormalizedConfigurationLatticeErrorBound
    (cutoff level arity forms coefficientBound ambient : ℕ) : ℝ :=
  majorantNormalizer (primorial cutoff) level ^ forms *
    ((squarefreeDivisorAssignments level forms).card *
      Real.log level ^ (2 * forms) *
        ((affineWrapPatternSupport arity forms coefficientBound).card *
          (2 * arity * level ^ (2 * forms) / ambient)))

theorem tendsto_primorialNormalizedConfigurationLatticeErrorBound_zero
    (cutoff level arity forms coefficientBound : ℕ) :
    Tendsto (primorialNormalizedConfigurationLatticeErrorBound
      cutoff level arity forms coefficientBound) atTop (𝓝 0) := by
  let coefficient : ℝ :=
    majorantNormalizer (primorial cutoff) level ^ forms *
      (squarefreeDivisorAssignments level forms).card *
      Real.log level ^ (2 * forms) *
      (affineWrapPatternSupport arity forms coefficientBound).card *
      (2 * arity * level ^ (2 * forms))
  have hLimit :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop :
        Tendsto (fun ambient : ℕ => (ambient : ℝ)) atTop atTop)).const_mul
        coefficient
  have hLimitZero : Tendsto
      (fun ambient : ℕ => coefficient * (ambient : ℝ)⁻¹)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using hLimit
  apply hLimitZero.congr'
  exact Eventually.of_forall fun ambient => by
    unfold primorialNormalizedConfigurationLatticeErrorBound
    dsimp [coefficient]
    rw [div_eq_mul_inv]
    ring

theorem normalized_envelopingMajorant_configurationAverage_sub_fixedPatternMain_le
    {cutoff level arity forms ambient coefficientBound residue : ℕ}
    (hLevel : 3 ≤ level) (hAmbient : 0 < ambient) (hResidue : 0 < residue)
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded coefficientBound family) :
    |configurationAverage hAmbient
          (fun point : Fin arity → ZMod ambient =>
            ∏ index, envelopingMajorant (primorial cutoff) residue level
              ((family index).evalMod point)) -
        majorantNormalizer (primorial cutoff) level ^ forms *
          signedFixedPatternMainTerm level ambient coefficientBound
            (primorial cutoff) residue hAmbient family| ≤
      primorialNormalizedConfigurationLatticeErrorBound
        cutoff level arity forms coefficientBound ambient := by
  rw [envelopingMajorant_configurationAverage_eq_squarefreeAssignmentSum
    hAmbient hResidue family]
  have hNormalizer : 0 ≤ majorantNormalizer (primorial cutoff) level :=
    Submission.SieveConditionedFactorBound.majorantNormalizer_nonnegative
      hLevel (primorial_pos cutoff)
  have hRaw := signedAssignmentSum_fixedPattern_error
    (wModulus := primorial cutoff) (residue := residue)
    (by omega : 2 ≤ level) hAmbient family hBounded
  rw [← mul_sub, abs_mul,
    abs_of_nonneg (pow_nonneg hNormalizer forms)]
  unfold primorialNormalizedConfigurationLatticeErrorBound
  exact mul_le_mul_of_nonneg_left hRaw (pow_nonneg hNormalizer forms)

theorem eventually_primorialEnvelopingMajorant_configurationAverage_abs_sub_one_lt
    (arity forms coefficientBound : ℕ)
    {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ᶠ level : ℕ in atTop,
        ∀ᶠ ambient : ℕ in atTop,
          ∀ {residue : ℕ} (hAmbient : 0 < ambient),
            0 < residue →
            ∀ family : Fin forms → AffineForm arity,
              AffineForm.FamilyCoefficientsBounded coefficientBound family →
              residue.Coprime (primorial cutoff) →
              (∀ prime ∈ assignmentPrimeRange level forms,
                (primorial cutoff).Coprime prime →
                  AffineForm.AdmissibleFamilyMod (N := prime) family) →
              |configurationAverage hAmbient
                  (fun point : Fin arity → ZMod ambient =>
                    ∏ index, envelopingMajorant
                      (primorial cutoff) residue level
                        ((family index).evalMod point)) - 1| < tolerance := by
  have hHalf : 0 < tolerance / 2 := by linarith
  filter_upwards
      [eventually_primorialNormalizedSignedFixedPatternMainTerm_abs_sub_one_lt
        forms hHalf] with cutoff hPatternCutoff
  filter_upwards [hPatternCutoff, eventually_ge_atTop 3] with
    level hPatternMain hLevel
  have hLattice : ∀ᶠ ambient : ℕ in atTop,
      primorialNormalizedConfigurationLatticeErrorBound
          cutoff level arity forms coefficientBound ambient < tolerance / 2 :=
    (tendsto_order.mp
      (tendsto_primorialNormalizedConfigurationLatticeErrorBound_zero
        cutoff level arity forms coefficientBound)).2
          (tolerance / 2) hHalf
  filter_upwards [hLattice] with ambient hLattice
  intro residue hAmbient hResiduePositive family hBounded hResidue hFamily
  have hAverageMain :=
    normalized_envelopingMajorant_configurationAverage_sub_fixedPatternMain_le
      (cutoff := cutoff) hLevel hAmbient hResiduePositive family hBounded
  have hPattern := hPatternMain hAmbient family hBounded hResidue hFamily
  calc
    |configurationAverage hAmbient
          (fun point : Fin arity → ZMod ambient =>
            ∏ index, envelopingMajorant (primorial cutoff) residue level
              ((family index).evalMod point)) - 1| =
        |(configurationAverage hAmbient
            (fun point : Fin arity → ZMod ambient =>
              ∏ index, envelopingMajorant (primorial cutoff) residue level
                ((family index).evalMod point)) -
            majorantNormalizer (primorial cutoff) level ^ forms *
              signedFixedPatternMainTerm level ambient coefficientBound
                (primorial cutoff) residue hAmbient family) +
          (majorantNormalizer (primorial cutoff) level ^ forms *
              signedFixedPatternMainTerm level ambient coefficientBound
                (primorial cutoff) residue hAmbient family - 1)| := by
      ring_nf
    _ ≤ |configurationAverage hAmbient
            (fun point : Fin arity → ZMod ambient =>
              ∏ index, envelopingMajorant (primorial cutoff) residue level
                ((family index).evalMod point)) -
            majorantNormalizer (primorial cutoff) level ^ forms *
              signedFixedPatternMainTerm level ambient coefficientBound
                (primorial cutoff) residue hAmbient family| +
          |majorantNormalizer (primorial cutoff) level ^ forms *
              signedFixedPatternMainTerm level ambient coefficientBound
                (primorial cutoff) residue hAmbient family - 1| :=
      abs_add_le _ _
    _ < tolerance / 2 + tolerance / 2 :=
      add_lt_add (hAverageMain.trans_lt hLattice) hPattern
    _ = tolerance := by ring

end Submission.SievePrimorialLinearForms
