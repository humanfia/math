import Submission.SieveMoebiusSecondNewman

open scoped BigOperators

namespace Submission.SieveMoebiusUniformFinite

open Filter Finset Metric
open Submission.SieveMoebiusSecondNewman
open Submission.SieveSelbergNormalization

noncomputable def boundedCofactorModuli
    (wModulus cutoff : ℕ) : Finset ℕ :=
  (Icc 1 cutoff).image fun divisor => wModulus * divisor

theorem eventually_uniform_coprimeMoebiusLogTransform
    (moduli : Finset ℕ) (hNonzero : ∀ modulus ∈ moduli, modulus ≠ 0)
    {error : ℝ} (hError : 0 < error) :
    ∀ᶠ bound : ℕ in atTop, ∀ modulus ∈ moduli,
      |coprimeMoebiusLogTransform (bound : ℝ) bound modulus -
        (modulus : ℝ) / Nat.totient modulus| < error := by
  rw [Finset.eventually_all]
  intro modulus hModulus
  letI : NeZero modulus := ⟨hNonzero modulus hModulus⟩
  have hLimit := tendsto_coprimeMoebiusLogTransform modulus
  simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp hLimit error hError)

theorem exists_uniform_coprimeMoebiusLogTransform_threshold
    (moduli : Finset ℕ) (hNonzero : ∀ modulus ∈ moduli, modulus ≠ 0)
    {error : ℝ} (hError : 0 < error) :
    ∃ threshold : ℕ, ∀ bound : ℕ, threshold ≤ bound →
      ∀ modulus ∈ moduli,
        |coprimeMoebiusLogTransform (bound : ℝ) bound modulus -
          (modulus : ℝ) / Nat.totient modulus| < error := by
  exact eventually_atTop.1
    (eventually_uniform_coprimeMoebiusLogTransform moduli hNonzero hError)

lemma boundedCofactorModuli_nonzero
    {wModulus cutoff : ℕ} (hW : 0 < wModulus) :
    ∀ modulus ∈ boundedCofactorModuli wModulus cutoff, modulus ≠ 0 := by
  intro modulus hModulus
  rw [boundedCofactorModuli, mem_image] at hModulus
  obtain ⟨divisor, hDivisor, rfl⟩ := hModulus
  exact Nat.mul_ne_zero hW.ne' (Nat.ne_of_gt (mem_Icc.mp hDivisor).1)

theorem exists_uniform_boundedCofactor_threshold
    {wModulus cutoff : ℕ} (hW : 0 < wModulus)
    {error : ℝ} (hError : 0 < error) :
    ∃ threshold : ℕ, ∀ bound : ℕ, threshold ≤ bound →
      ∀ divisor ∈ Icc 1 cutoff,
        |coprimeMoebiusLogTransform (bound : ℝ) bound (wModulus * divisor) -
          (wModulus * divisor : ℝ) / Nat.totient (wModulus * divisor)| < error := by
  obtain ⟨threshold, hThreshold⟩ :=
    exists_uniform_coprimeMoebiusLogTransform_threshold
      (boundedCofactorModuli wModulus cutoff)
      (boundedCofactorModuli_nonzero hW) hError
  refine ⟨threshold, fun bound hBound divisor hDivisor => ?_⟩
  simpa only [Nat.cast_mul] using
    hThreshold bound hBound (wModulus * divisor)
      (mem_image.mpr ⟨divisor, hDivisor, rfl⟩)

end Submission.SieveMoebiusUniformFinite
