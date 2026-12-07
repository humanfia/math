import Submission.SieveAllocationPrimorialSupport
import Submission.SieveExceptionalPrime
import Submission.SievePrimorialLinearForms

open scoped BigOperators Topology

namespace Submission.SievePrimorialBudgetAdmissibility

open Filter Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.SieveAllocationPrimorialSupport
open Submission.SieveEffective
open Submission.SieveExceptionalPrime
open Submission.SieveExpansion
open Submission.SieveMajorant
open Submission.SievePrimorialLinearForms
open Submission.SieveSignedPrimeOuter

lemma prime_of_mem_assignmentPrimeRange
    {level forms prime : ℕ}
    (hPrime : prime ∈ assignmentPrimeRange level forms) :
    prime.Prime := by
  change prime ∈ (Icc 2 (level ^ (2 * forms))).filter Nat.Prime at hPrime
  exact (Finset.mem_filter.mp hPrime).2

theorem admissibleFamilyMod_of_mem_assignmentPrimeRange_coprime_primorial
    {cutoff level arity forms coefficientBound prime ambient : ℕ}
    (hCutoff : coefficientExceptionalPrimeBound coefficientBound ≤ cutoff)
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded coefficientBound family)
    (hAmbient : AffineForm.AdmissibleFamilyMod (N := ambient) family)
    (hPrimeRange : prime ∈ assignmentPrimeRange level forms)
    (hCoprime : (primorial cutoff).Coprime prime) :
    AffineForm.AdmissibleFamilyMod (N := prime) family := by
  have hPrime := prime_of_mem_assignmentPrimeRange hPrimeRange
  have hCutoffPrime := cutoff_lt_of_prime_coprime_primorial hPrime hCoprime
  exact admissibleFamilyMod_of_large_prime family hBounded hAmbient
    (lt_of_le_of_lt hCutoff hCutoffPrime)

theorem eventually_primorialEnvelopingMajorant_configurationAverage_abs_sub_one_lt_of_ambient
    (arity forms coefficientBound : ℕ)
    {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ᶠ level : ℕ in atTop,
        ∀ᶠ ambient : ℕ in atTop,
          ∀ {residue : ℕ} (hAmbientPositive : 0 < ambient),
            0 < residue →
            ∀ family : Fin forms → AffineForm arity,
              AffineForm.FamilyCoefficientsBounded coefficientBound family →
              AffineForm.AdmissibleFamilyMod (N := ambient) family →
              residue.Coprime (primorial cutoff) →
              |configurationAverage hAmbientPositive
                  (fun point : Fin arity → ZMod ambient =>
                    ∏ index, envelopingMajorant
                      (primorial cutoff) residue level
                        ((family index).evalMod point)) - 1| < tolerance := by
  filter_upwards
      [eventually_primorialEnvelopingMajorant_configurationAverage_abs_sub_one_lt
        arity forms coefficientBound hTolerance,
        eventually_ge_atTop (coefficientExceptionalPrimeBound coefficientBound)]
    with cutoff hAverage hCutoff
  filter_upwards [hAverage] with level hAverage
  filter_upwards [hAverage] with ambient hAverage
  intro residue hAmbientPositive hResiduePositive family hBounded
    hAmbient hResidue
  exact hAverage hAmbientPositive hResiduePositive family hBounded hResidue
    (fun prime hPrimeRange hCoprime =>
      admissibleFamilyMod_of_mem_assignmentPrimeRange_coprime_primorial
        hCutoff family hBounded hAmbient hPrimeRange hCoprime)

end Submission.SievePrimorialBudgetAdmissibility
