import Submission.SieveHyperplanePair

namespace Submission.SieveExceptionalPrime

open Submission.LinearForms
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveHyperplanePair
open Submission.SieveLocalPrime
open Submission.SievePrimewise

def coefficientExceptionalPrimeBound (bound : ℕ) : ℕ :=
  max bound (2 * bound ^ 2)

lemma intCast_ne_zero_of_natAbs_lt
    {modulus : ℕ} {value : ℤ} (hValue : value ≠ 0)
    (hSmall : value.natAbs < modulus) : (value : ZMod modulus) ≠ 0 := by
  intro hCast
  have hDvd : (modulus : ℤ) ∣ value :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd value modulus).mp hCast
  apply hValue
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hDvd
  simpa using hSmall

lemma coefficientMinor_natAbs_le
    {arity : ℕ} {bound : ℕ} {first second : AffineForm arity}
    (hFirst : first.CoefficientsBounded bound)
    (hSecond : second.CoefficientsBounded bound) (left right : Fin arity) :
    (first.coefficient left * second.coefficient right -
        first.coefficient right * second.coefficient left).natAbs ≤
      2 * bound ^ 2 := by
  calc
    (first.coefficient left * second.coefficient right -
        first.coefficient right * second.coefficient left).natAbs ≤
        (first.coefficient left * second.coefficient right).natAbs +
          (first.coefficient right * second.coefficient left).natAbs :=
      Int.natAbs_sub_le _ _
    _ = (first.coefficient left).natAbs * (second.coefficient right).natAbs +
          (first.coefficient right).natAbs * (second.coefficient left).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul]
    _ ≤ bound * bound + bound * bound := by
      gcongr
      · exact hFirst.2 left
      · exact hSecond.2 right
      · exact hFirst.2 right
      · exact hSecond.2 left
    _ = 2 * bound ^ 2 := by ring

theorem admissibleFamilyMod_of_large_prime
    {arity forms ambient prime bound : ℕ}
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded bound family)
    (hAmbient : AffineForm.AdmissibleFamilyMod (N := ambient) family)
    (hLarge : coefficientExceptionalPrimeBound bound < prime) :
    AffineForm.AdmissibleFamilyMod (N := prime) family := by
  constructor
  · intro index
    obtain ⟨coordinate, hCoordinate⟩ := hAmbient.1 index
    refine ⟨coordinate, intCast_ne_zero_of_natAbs_lt ?_ ?_⟩
    · intro hZero
      rw [hZero] at hCoordinate
      exact hCoordinate Int.cast_zero
    · exact (hBounded index).2 coordinate |>.trans_lt
        (lt_of_le_of_lt (le_max_left _ _) hLarge)
  · intro first second hNe hProportional
    have hAmbientPair := hAmbient.2 first second hNe
    simp only [AffineForm.LinearPartsProportionalMod] at hAmbientPair
    push Not at hAmbientPair
    obtain ⟨left, right, hMinorAmbient⟩ := hAmbientPair
    let minor := (family first).coefficient left * (family second).coefficient right -
      (family first).coefficient right * (family second).coefficient left
    have hMinorNonzero : minor ≠ 0 := by
      intro hZero
      apply hMinorAmbient
      have hInteger :
          (family first).coefficient left * (family second).coefficient right =
            (family first).coefficient right * (family second).coefficient left :=
        sub_eq_zero.mp hZero
      simpa only [Int.cast_mul] using
        congrArg (fun value : ℤ => (value : ZMod ambient)) hInteger
    have hMinorSmall : minor.natAbs < prime :=
      (coefficientMinor_natAbs_le (hBounded first) (hBounded second) left right).trans_lt
        (lt_of_le_of_lt (le_max_right _ _) hLarge)
    have hMinorCast : (minor : ZMod prime) ≠ 0 :=
      intCast_ne_zero_of_natAbs_lt hMinorNonzero hMinorSmall
    apply hMinorCast
    dsimp [minor]
    push_cast
    rw [hProportional left right]
    ring

lemma exceptionalPrimeBound_lt_of_not_dvd_primorial
    {prime bound w : ℕ} (hPrime : prime.Prime)
    (hBound : coefficientExceptionalPrimeBound bound ≤ w)
    (hPrimeW : ¬prime ∣ primorial w) :
    coefficientExceptionalPrimeBound bound < prime := by
  have hNotLe : ¬prime ≤ w := by
    intro hLe
    exact hPrimeW (hPrime.dvd_primorial_iff.mpr hLe)
  omega

theorem primeDensity_le_one_div_sq_of_two_le_selected_primorial
    {arity forms level ambient prime bound w residue : ℕ}
    (hPrime : prime.Prime)
    (hBound : coefficientExceptionalPrimeBound bound ≤ w)
    (hPrimeW : ¬prime ∣ primorial w)
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded bound family)
    (hAmbient : AffineForm.AdmissibleFamilyMod (N := ambient) family)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (hTwo : 2 ≤ (primeSelectedIndices prime assignment).card) :
    sieveConfigurationDensity hPrime.pos (primorial w) residue family
        (primePowerAssignment prime assignment) ≤ (1 / prime) ^ 2 := by
  apply primeDensity_le_one_div_sq_of_two_le_selected hPrime hPrimeW family
    (admissibleFamilyMod_of_large_prime family hBounded hAmbient
      (exceptionalPrimeBound_lt_of_not_dvd_primorial hPrime hBound hPrimeW))
    assignment hAssignment hTwo

end Submission.SieveExceptionalPrime
