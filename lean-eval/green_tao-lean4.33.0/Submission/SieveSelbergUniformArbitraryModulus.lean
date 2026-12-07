import Submission.SieveSelbergUniformVaryingModulus

open scoped BigOperators

namespace Submission.SieveSelbergUniformArbitraryModulus

open Finset
open Submission.SieveSelbergNormalization
open Submission.SieveSelbergSmoothMass
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveSelbergUniformVaryingModulus

noncomputable def primeRadical (value : ℕ) : ℕ :=
  ∏ prime ∈ value.primeFactors, prime

lemma primeRadical_dvd (value : ℕ) : primeRadical value ∣ value := by
  exact Nat.prod_primeFactors_dvd value

lemma primeRadical_pos {value : ℕ} (hValue : 0 < value) :
    0 < primeRadical value := by
  exact Nat.pos_of_dvd_of_pos (primeRadical_dvd value) hValue

lemma primeFactors_primeRadical (value : ℕ) :
    (primeRadical value).primeFactors = value.primeFactors := by
  exact Nat.primeFactors_prod_primeFactors value

lemma primeRadical_squarefree (value : ℕ) : Squarefree (primeRadical value) := by
  unfold primeRadical
  refine Finset.squarefree_prod_of_pairwise_isCoprime
    (fun first hFirst second hSecond hNe => ?_)
    (fun prime hPrime => (Nat.prime_of_mem_primeFactors hPrime).squarefree)
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes
    (Nat.prime_of_mem_primeFactors hFirst)
    (Nat.prime_of_mem_primeFactors hSecond)).mpr hNe

lemma coprime_primeRadical_iff
    {value other : ℕ} (hValue : 0 < value) (hOther : 0 < other) :
    (primeRadical value).Coprime other ↔ value.Coprime other := by
  rw [← Nat.disjoint_primeFactors (primeRadical_pos hValue).ne' hOther.ne',
    ← Nat.disjoint_primeFactors hValue.ne' hOther.ne',
    primeFactors_primeRadical]

lemma coprimeDivisorSupport_mul_primeRadical
    {wModulus factorsProduct : ℕ} (hFactors : 0 < factorsProduct)
    (bound : ℕ) :
    coprimeDivisorSupport bound
        (wModulus * primeRadical factorsProduct) =
      coprimeDivisorSupport bound (wModulus * factorsProduct) := by
  classical
  ext divisor
  simp only [mem_coprimeDivisorSupport]
  constructor
  · rintro ⟨hDivisor, hCoprime⟩
    have hDivisorPositive := (Submission.SieveExpansion.mem_divisorSupport.mp
      hDivisor).1
    have hParts := Nat.coprime_mul_iff_left.mp hCoprime
    exact ⟨hDivisor, Nat.coprime_mul_iff_left.mpr ⟨hParts.1,
      (coprime_primeRadical_iff hFactors hDivisorPositive).mp hParts.2⟩⟩
  · rintro ⟨hDivisor, hCoprime⟩
    have hDivisorPositive := (Submission.SieveExpansion.mem_divisorSupport.mp
      hDivisor).1
    have hParts := Nat.coprime_mul_iff_left.mp hCoprime
    exact ⟨hDivisor, Nat.coprime_mul_iff_left.mpr ⟨hParts.1,
      (coprime_primeRadical_iff hFactors hDivisorPositive).mpr hParts.2⟩⟩

theorem coprimeMoebiusLogTransform_mul_primeRadical
    {wModulus factorsProduct : ℕ} (hFactors : 0 < factorsProduct)
    (scale : ℝ) (bound : ℕ) :
    coprimeMoebiusLogTransform scale bound
        (wModulus * primeRadical factorsProduct) =
      coprimeMoebiusLogTransform scale bound (wModulus * factorsProduct) := by
  unfold coprimeMoebiusLogTransform
  rw [coprimeDivisorSupport_mul_primeRadical hFactors]

theorem abs_floorScaledTransform_mul_le_factoredMass
    {level wModulus divisor factorsProduct : ℕ} {constant : ℝ}
    (hW : 0 < wModulus) (hDivisorPositive : 0 < divisor)
    (hFactors : 0 < factorsProduct)
    (hCoprime : wModulus.Coprime factorsProduct)
    (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant) :
    |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
        (level / divisor) (wModulus * factorsProduct)| ≤
      (constant + (wModulus : ℝ) / Nat.totient wModulus) *
        factoredReciprocalMass factorsProduct.primeFactors := by
  have hRadicalCoprime :
      wModulus.Coprime (primeRadical factorsProduct) :=
    hCoprime.of_dvd_right (primeRadical_dvd factorsProduct)
  have hBound := abs_floorScaledTransform_mul_squarefree_le_factoredMass
    (level := level) hW hDivisorPositive hRadicalCoprime
      (primeRadical_squarefree factorsProduct) hConstant hEnvelope
  rw [coprimeMoebiusLogTransform_mul_primeRadical hFactors,
    primeFactors_primeRadical] at hBound
  exact hBound

end Submission.SieveSelbergUniformArbitraryModulus
