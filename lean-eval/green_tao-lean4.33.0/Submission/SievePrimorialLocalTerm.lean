import Submission.SievePrimorialInteractionDecay
import Submission.SieveSelbergDiagonalComparison

open scoped BigOperators Topology

namespace Submission.SievePrimorialLocalTerm

open Filter
open Submission.LinearForms
open Submission.SieveConditionedFactorBound
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SievePrimorialInteractionDecay
open Submission.SievePrimorialTransformEnvelope
open Submission.SieveSelbergDiagonalComparison
open Submission.SieveSignedPattern
open Submission.SieveSignedPrimeOuter

lemma normalizedSignedAssignmentInteractionError_abs_le_amplified
    {arity forms level cutoff residue : ℕ}
    (family : Fin forms → AffineForm arity) (hLevel : 3 ≤ level) :
    |majorantNormalizer (primorial cutoff) level ^ forms *
        signedAssignmentInteractionError level (primorial cutoff) residue family| ≤
      (((((primorial cutoff : ℕ) : ℝ) /
          Nat.totient (primorial cutoff)) ^ 2 *
        majorantNormalizer (primorial cutoff) level) ^ forms) *
      |signedAssignmentInteractionError level
        (primorial cutoff) residue family| := by
  have hNormalizer : 0 ≤ majorantNormalizer (primorial cutoff) level :=
    majorantNormalizer_nonnegative hLevel (primorial_pos cutoff)
  have hRatioSq :
      1 ≤ ((((primorial cutoff : ℕ) : ℝ) /
        Nat.totient (primorial cutoff)) ^ 2) := by
    simpa [primorialTotientRatio] using
      (one_le_pow₀ (one_le_primorialTotientRatio cutoff) :
        1 ≤ primorialTotientRatio cutoff ^ 2)
  have hBase : majorantNormalizer (primorial cutoff) level ≤
      ((((primorial cutoff : ℕ) : ℝ) /
          Nat.totient (primorial cutoff)) ^ 2 *
        majorantNormalizer (primorial cutoff) level) := by
    calc
      majorantNormalizer (primorial cutoff) level =
          1 * majorantNormalizer (primorial cutoff) level := by ring
      _ ≤ ((((primorial cutoff : ℕ) : ℝ) /
            Nat.totient (primorial cutoff)) ^ 2) *
          majorantNormalizer (primorial cutoff) level :=
        mul_le_mul_of_nonneg_right hRatioSq hNormalizer
  rw [abs_mul, abs_of_nonneg (pow_nonneg hNormalizer forms)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hNormalizer hBase forms) (abs_nonneg _)

lemma tendsto_primorialIndependentMainTerm_normalized
    (cutoff forms : ℕ) :
    Tendsto (fun level : ℕ =>
      majorantNormalizer (primorial cutoff) level ^ forms *
        independentSignedMainTerm level forms (primorial cutoff))
      atTop (𝓝 1) := by
  have hScalar : Tendsto (fun level : ℕ =>
      (majorantNormalizer (primorial cutoff) level *
        oneFormSelbergFactor level (primorial cutoff)) ^ forms)
      atTop (𝓝 1) := by
    simpa using
      (tendsto_majorantNormalizer_mul_oneFormSelbergFactor
        (primorial_pos cutoff)).pow forms
  apply hScalar.congr'
  exact Eventually.of_forall fun level => by
    dsimp
    rw [independentSignedMainTerm_eq_pow, mul_pow]

theorem eventually_primorialNormalizedSignedAssignmentLocalTerm_abs_sub_one_lt
    (forms : ℕ) {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ᶠ level : ℕ in atTop,
        ∀ {arity residue : ℕ} (family : Fin forms → AffineForm arity),
          residue.Coprime (primorial cutoff) →
          (∀ prime ∈ assignmentPrimeRange level forms,
            (primorial cutoff).Coprime prime →
              AffineForm.AdmissibleFamilyMod (N := prime) family) →
          |majorantNormalizer (primorial cutoff) level ^ forms *
              signedAssignmentLocalTerm level
                (primorial cutoff) residue family - 1| < tolerance := by
  have hHalf : 0 < tolerance / 2 := by linarith
  filter_upwards [eventually_normalizedSignedAssignmentInteractionError_abs_lt
      forms hHalf] with cutoff hInteraction
  have hIndependentAbs : Tendsto (fun level : ℕ =>
      |majorantNormalizer (primorial cutoff) level ^ forms *
          independentSignedMainTerm level forms (primorial cutoff) - 1|)
      atTop (𝓝 0) := by
    simpa using
      ((tendsto_primorialIndependentMainTerm_normalized cutoff forms).sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ))
          atTop (𝓝 1))).abs
  have hIndependent : ∀ᶠ level : ℕ in atTop,
      |majorantNormalizer (primorial cutoff) level ^ forms *
          independentSignedMainTerm level forms (primorial cutoff) - 1| <
        tolerance / 2 :=
    (tendsto_order.mp hIndependentAbs).2 (tolerance / 2) hHalf
  filter_upwards [hIndependent, eventually_ge_atTop 3] with
    level hIndependent hLevel
  intro arity residue family hResidue hFamily
  have hActualInteraction :
      |majorantNormalizer (primorial cutoff) level ^ forms *
          signedAssignmentInteractionError level
            (primorial cutoff) residue family| < tolerance / 2 :=
    (normalizedSignedAssignmentInteractionError_abs_le_amplified
      family hLevel).trans_lt
        (hInteraction family hLevel hResidue hFamily)
  rw [signedAssignmentLocalTerm_eq_independent_add_error family]
  calc
    |majorantNormalizer (primorial cutoff) level ^ forms *
          (independentSignedMainTerm level forms (primorial cutoff) +
            signedAssignmentInteractionError level
              (primorial cutoff) residue family) - 1| =
        |(majorantNormalizer (primorial cutoff) level ^ forms *
              independentSignedMainTerm level forms (primorial cutoff) - 1) +
          majorantNormalizer (primorial cutoff) level ^ forms *
            signedAssignmentInteractionError level
              (primorial cutoff) residue family| := by
      ring_nf
    _ ≤ |majorantNormalizer (primorial cutoff) level ^ forms *
            independentSignedMainTerm level forms (primorial cutoff) - 1| +
          |majorantNormalizer (primorial cutoff) level ^ forms *
            signedAssignmentInteractionError level
              (primorial cutoff) residue family| := abs_add_le _ _
    _ < tolerance / 2 + tolerance / 2 :=
      add_lt_add hIndependent hActualInteraction
    _ = tolerance := by ring

end Submission.SievePrimorialLocalTerm
