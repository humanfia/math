import Submission.SieveSelbergEulerProductBound

open scoped BigOperators

namespace Submission.SieveSelbergEulerSummable

open Finset
open Submission.SieveSelbergEulerConvolution
open Submission.SieveSelbergEulerCorrection
open Submission.SieveSelbergEulerLocalNorm
open Submission.SieveSelbergEulerProductBound

lemma summable_abs_reciprocalEulerCorrection_smoothNumbers
    (wModulus bound : ℕ) :
    Summable fun value : bound.smoothNumbers =>
      |reciprocalEulerCorrection wModulus value| := by
  let correctionNorm : ℕ → ℝ := fun value =>
    |reciprocalEulerCorrection wModulus value|
  have hOne : correctionNorm 1 = 1 := by
    simp [correctionNorm]
  have hMultiplicative :
      ∀ {left right : ℕ}, left.Coprime right →
        correctionNorm (left * right) =
          correctionNorm left * correctionNorm right := by
    intro left right hCoprime
    simp only [correctionNorm]
    rw [(reciprocalEulerCorrection_isMultiplicative wModulus).map_mul_of_coprime
      hCoprime, abs_mul]
  have hLocalSummable : ∀ {prime : ℕ}, prime.Prime →
      Summable fun exponent : ℕ => ‖correctionNorm (prime ^ exponent)‖ := by
    intro prime hPrime
    simpa [correctionNorm, Real.norm_eq_abs] using
      summable_abs_reciprocalEulerCorrection_prime_pow wModulus hPrime
  have hEuler :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
      hOne hMultiplicative hLocalSummable bound
  simpa [correctionNorm, Real.norm_eq_abs] using hEuler.1

lemma sum_range_abs_reciprocalEulerCorrection_le
    {wModulus : ℕ} (hW : 0 < wModulus) (bound : ℕ) :
    (∑ value ∈ range bound,
        |reciprocalEulerCorrection wModulus value|) ≤
      reciprocalEulerGlobalNormBound wModulus := by
  let positiveRange : Finset ℕ := (range bound).erase 0
  let rangeEmbedding : positiveRange ↪ bound.smoothNumbers :=
    ⟨fun value =>
      ⟨value, Nat.mem_smoothNumbers_of_lt
        (Nat.pos_of_ne_zero (by
          have hMember := Finset.mem_erase.mp value.property
          exact hMember.1))
        (by
          have hMember := Finset.mem_erase.mp value.property
          exact Finset.mem_range.mp hMember.2)⟩,
      fun left right hEqual => by
        apply Subtype.ext
        exact congrArg (fun value : bound.smoothNumbers => (value : ℕ)) hEqual⟩
  let smoothRange := positiveRange.attach.map rangeEmbedding
  have hRemoveZero :
      (∑ value ∈ range bound,
          |reciprocalEulerCorrection wModulus value|) =
        ∑ value ∈ positiveRange,
          |reciprocalEulerCorrection wModulus value| := by
    have hZero : |reciprocalEulerCorrection wModulus 0| = 0 := by
      simp
    exact (Finset.sum_erase (range bound) hZero).symm
  have hMap :
      (∑ value ∈ positiveRange,
          |reciprocalEulerCorrection wModulus value|) =
        ∑ value ∈ smoothRange,
          |reciprocalEulerCorrection wModulus value| := by
    unfold smoothRange
    rw [sum_map]
    calc
      (∑ value ∈ positiveRange,
          |reciprocalEulerCorrection wModulus value|) =
        ∑ value ∈ positiveRange.attach,
          |reciprocalEulerCorrection wModulus value| :=
        (Finset.sum_attach positiveRange fun value =>
          |reciprocalEulerCorrection wModulus value|).symm
      _ = ∑ value ∈ positiveRange.attach,
          |reciprocalEulerCorrection wModulus (rangeEmbedding value)| := by
        rfl
  rw [hRemoveZero, hMap]
  calc
    (∑ value ∈ smoothRange,
        |reciprocalEulerCorrection wModulus value|) ≤
      ∑' value : bound.smoothNumbers,
        |reciprocalEulerCorrection wModulus value| :=
      (summable_abs_reciprocalEulerCorrection_smoothNumbers
        wModulus bound).sum_le_tsum smoothRange
          (fun value hValue => abs_nonneg _)
    _ = ∏ prime ∈ bound.primesBelow,
        reciprocalEulerCorrectionLocalNorm wModulus prime :=
      tsum_smoothNumbers_abs_reciprocalEulerCorrection wModulus bound
    _ ≤ reciprocalEulerGlobalNormBound wModulus :=
      localNorm_product_le_globalBound hW bound

theorem summable_abs_reciprocalEulerCorrection
    {wModulus : ℕ} (hW : 0 < wModulus) :
    Summable fun value : ℕ =>
      |reciprocalEulerCorrection wModulus value| := by
  apply summable_of_sum_range_le (fun value => abs_nonneg _)
  exact sum_range_abs_reciprocalEulerCorrection_le hW

theorem tsum_abs_reciprocalEulerCorrection_le
    {wModulus : ℕ} (hW : 0 < wModulus) :
    (∑' value : ℕ, |reciprocalEulerCorrection wModulus value|) ≤
      reciprocalEulerGlobalNormBound wModulus := by
  apply Real.tsum_le_of_sum_range_le (fun value => abs_nonneg _)
  exact sum_range_abs_reciprocalEulerCorrection_le hW

end Submission.SieveSelbergEulerSummable
