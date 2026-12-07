import Submission.SievePrimorialLocalTerm

open scoped BigOperators Topology

namespace Submission.SievePrimorialPatternMain

open Filter Finset
open Submission.LinearForms
open Submission.SieveCellAssembly
open Submission.SieveExpansion
open Submission.SieveFixedPatternLocal
open Submission.SievePrimorialLocalTerm
open Submission.SieveSignedPattern
open Submission.SieveSignedPrimeOuter
open Submission.SieveWrapCells

theorem normalized_signedFixedPatternMainTerm_sub_one_le_of_local
    {arity forms level ambient coefficientBound wModulus residue : ℕ}
    (hAmbient : 0 < ambient) (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded coefficientBound family)
    (scale error : ℝ)
    (hLocal : ∀ pattern ∈
      affineWrapPatternSupport arity forms coefficientBound,
      |scale * signedFixedPatternLocalTerm level wModulus residue ambient
          family pattern - 1| ≤ error) :
    |scale * signedFixedPatternMainTerm level ambient coefficientBound
        wModulus residue hAmbient family - 1| ≤ error := by
  rw [signedFixedPatternMainTerm_eq_patternSum hAmbient family]
  have hOne : (1 : ℝ) =
      ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        fixedPatternWeight hAmbient family pattern * 1 := by
    rw [← Finset.sum_mul, fixedPatternWeight_sum hAmbient family hBounded,
      one_mul]
  rw [hOne, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        (scale * (fixedPatternWeight hAmbient family pattern *
            signedFixedPatternLocalTerm level wModulus residue ambient
              family pattern) -
          fixedPatternWeight hAmbient family pattern * 1)| ≤
      ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        |scale * (fixedPatternWeight hAmbient family pattern *
            signedFixedPatternLocalTerm level wModulus residue ambient
              family pattern) -
          fixedPatternWeight hAmbient family pattern * 1| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        fixedPatternWeight hAmbient family pattern *
          |scale * signedFixedPatternLocalTerm level wModulus residue ambient
            family pattern - 1| := by
      apply Finset.sum_congr rfl
      intro pattern hPattern
      rw [show scale * (fixedPatternWeight hAmbient family pattern *
              signedFixedPatternLocalTerm level wModulus residue ambient
                family pattern) -
            fixedPatternWeight hAmbient family pattern * 1 =
          fixedPatternWeight hAmbient family pattern *
            (scale * signedFixedPatternLocalTerm level wModulus residue ambient
              family pattern - 1) by ring,
        abs_mul,
        abs_of_nonneg (fixedPatternWeight_nonnegative hAmbient family pattern)]
    _ ≤ ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        fixedPatternWeight hAmbient family pattern * error := by
      apply Finset.sum_le_sum
      intro pattern hPattern
      exact mul_le_mul_of_nonneg_left (hLocal pattern hPattern)
        (fixedPatternWeight_nonnegative hAmbient family pattern)
    _ = error := by
      rw [← Finset.sum_mul, fixedPatternWeight_sum hAmbient family hBounded,
        one_mul]

theorem eventually_primorialNormalizedSignedFixedPatternMainTerm_abs_sub_one_lt
    (forms : ℕ) {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ᶠ level : ℕ in atTop,
        ∀ {arity ambient coefficientBound residue : ℕ}
          (hAmbient : 0 < ambient) (family : Fin forms → AffineForm arity),
          AffineForm.FamilyCoefficientsBounded coefficientBound family →
          residue.Coprime (primorial cutoff) →
          (∀ prime ∈ assignmentPrimeRange level forms,
            (primorial cutoff).Coprime prime →
              AffineForm.AdmissibleFamilyMod (N := prime) family) →
          |majorantNormalizer (primorial cutoff) level ^ forms *
              signedFixedPatternMainTerm level ambient coefficientBound
                (primorial cutoff) residue hAmbient family - 1| < tolerance := by
  have hHalf : 0 < tolerance / 2 := by linarith
  filter_upwards
      [eventually_primorialNormalizedSignedAssignmentLocalTerm_abs_sub_one_lt
        forms hHalf] with cutoff hLocalCutoff
  filter_upwards [hLocalCutoff] with level hLocal
  intro arity ambient coefficientBound residue hAmbient family hBounded
    hResidue hFamily
  have hPatternLocal : ∀ pattern ∈
      affineWrapPatternSupport arity forms coefficientBound,
      |majorantNormalizer (primorial cutoff) level ^ forms *
          signedFixedPatternLocalTerm level (primorial cutoff) residue ambient
            family pattern - 1| ≤ tolerance / 2 := by
    intro pattern hPattern
    rw [signedFixedPatternLocalTerm_eq_shiftedFamily]
    exact (hLocal (shiftedPatternFamily ambient pattern family) hResidue
      (fun prime hPrime hCoprime =>
        (shiftedPatternFamily_admissibleMod_iff pattern family).mpr
          (hFamily prime hPrime hCoprime))).le
  exact (normalized_signedFixedPatternMainTerm_sub_one_le_of_local
    hAmbient family hBounded
      (majorantNormalizer (primorial cutoff) level ^ forms) (tolerance / 2)
      hPatternLocal).trans_lt (by linarith)

end Submission.SievePrimorialPatternMain
