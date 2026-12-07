import Submission.SieveSelbergEulerAsymptotic
import Mathlib.NumberTheory.SmoothNumbers

open scoped ArithmeticFunction.Moebius BigOperators

namespace Submission.SieveSelbergVaryingModulus

open Finset

noncomputable def realCoprimeMoebiusCoefficient
    (modulus : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun value =>
    if modulus.Coprime value then
      (ArithmeticFunction.moebius value : ℝ)
    else 0, by simp⟩

@[simp] lemma realCoprimeMoebiusCoefficient_apply
    (modulus value : ℕ) :
    realCoprimeMoebiusCoefficient modulus value =
      if modulus.Coprime value then
        (ArithmeticFunction.moebius value : ℝ)
      else 0 := rfl

lemma realCoprimeMoebiusCoefficient_isMultiplicative
    (modulus : ℕ) :
    (realCoprimeMoebiusCoefficient modulus).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp, ?_⟩
  intro left right hLeft hRight hCoprime
  simp only [realCoprimeMoebiusCoefficient_apply,
    Nat.coprime_mul_iff_right]
  have hMu :
      (ArithmeticFunction.moebius (left * right) : ℝ) =
        (ArithmeticFunction.moebius left : ℝ) *
          ArithmeticFunction.moebius right := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hCoprime]
    norm_cast
  by_cases hLeftModulus : modulus.Coprime left
  · by_cases hRightModulus : modulus.Coprime right
    · rw [if_pos ⟨hLeftModulus, hRightModulus⟩,
        if_pos hLeftModulus, if_pos hRightModulus, hMu]
    · rw [if_neg (fun hBoth => hRightModulus hBoth.2),
        if_pos hLeftModulus, if_neg hRightModulus, mul_zero]
  · rw [if_neg (fun hBoth => hLeftModulus hBoth.1),
      if_neg hLeftModulus, zero_mul]

noncomputable def factoredZetaCoefficient
    (factors : Finset ℕ) : ArithmeticFunction ℝ :=
  ⟨fun value => if value ∈ Nat.factoredNumbers factors then 1 else 0, by
    split_ifs with hZero
    · exact (hZero.1 rfl).elim
    · rfl⟩

@[simp] lemma factoredZetaCoefficient_apply
    (factors : Finset ℕ) (value : ℕ) :
    factoredZetaCoefficient factors value =
      if value ∈ Nat.factoredNumbers factors then 1 else 0 := rfl

lemma factoredZetaCoefficient_isMultiplicative
    (factors : Finset ℕ) :
    (factoredZetaCoefficient factors).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by
    rw [factoredZetaCoefficient_apply, if_pos]
    exact Nat.mem_factoredNumbers_of_primeFactors_subset one_ne_zero (by simp), ?_⟩
  intro left right hLeft hRight hCoprime
  have hMembership :
      left * right ∈ Nat.factoredNumbers factors ↔
        left ∈ Nat.factoredNumbers factors ∧
          right ∈ Nat.factoredNumbers factors := by
    constructor
    · intro hProduct
      exact ⟨Nat.mem_factoredNumbers_of_dvd hProduct (dvd_mul_right left right),
        Nat.mem_factoredNumbers_of_dvd hProduct (dvd_mul_left right left)⟩
    · rintro ⟨hLeftFactor, hRightFactor⟩
      exact Nat.mul_mem_factoredNumbers hLeftFactor hRightFactor
  simp only [factoredZetaCoefficient_apply, hMembership]
  by_cases hLeftFactor : left ∈ Nat.factoredNumbers factors <;>
    by_cases hRightFactor : right ∈ Nat.factoredNumbers factors <;>
    simp [hLeftFactor, hRightFactor]

lemma prime_pow_mem_factoredNumbers_iff
    (factors : Finset ℕ) {prime exponent : ℕ} (hPrime : prime.Prime) :
    prime ^ exponent ∈ Nat.factoredNumbers factors ↔
      exponent = 0 ∨ prime ∈ factors := by
  constructor
  · intro hFactored
    by_cases hExponent : exponent = 0
    · exact Or.inl hExponent
    · right
      exact Nat.mem_factoredNumbers'.mp hFactored prime hPrime
        (dvd_pow_self prime hExponent)
  · rintro (rfl | hPrimeFactor)
    · exact Nat.mem_factoredNumbers_of_primeFactors_subset one_ne_zero (by simp)
    · rw [Nat.mem_factoredNumbers']
      intro other hOther hOtherDvd
      have hOtherPrime : other = prime :=
        (Nat.dvd_prime hPrime).mp (hOther.dvd_of_dvd_pow hOtherDvd)
          |>.resolve_left hOther.ne_one
      simpa [hOtherPrime] using hPrimeFactor

lemma sum_moebius_prime_pow
    {prime : ℕ} (hPrime : prime.Prime) (exponent : ℕ) :
    (∑ index ∈ range (exponent + 1),
        (ArithmeticFunction.moebius (prime ^ index) : ℝ)) =
      if exponent = 0 then 1 else 0 := by
  have hConvolution := congrArg
    (fun function : ArithmeticFunction ℝ => function (prime ^ exponent))
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  rw [ArithmeticFunction.mul_apply, ← Nat.map_div_right_divisors,
    Finset.sum_map, Nat.divisors_prime_pow hPrime, Finset.sum_map] at hConvolution
  simp only [Function.Embedding.coeFn_mk,
    ArithmeticFunction.intCoe_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at hConvolution
  have hRemoveZeta :
      (∑ index ∈ range (exponent + 1),
          (ArithmeticFunction.moebius (prime ^ index) : ℝ) *
            ((if prime ^ exponent / prime ^ index = 0 then 0 else 1 : ℕ) : ℝ)) =
        ∑ index ∈ range (exponent + 1),
          (ArithmeticFunction.moebius (prime ^ index) : ℝ) := by
    apply Finset.sum_congr rfl
    intro index hIndex
    have hIndexLe : index ≤ exponent :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hIndex)
    have hQuotientPositive : 0 < prime ^ exponent / prime ^ index :=
      Nat.div_pos (Nat.pow_le_pow_right hPrime.pos hIndexLe) (pow_pos hPrime.pos _)
    rw [if_neg hQuotientPositive.ne', Nat.cast_one, mul_one]
  change (∑ index ∈ range (exponent + 1),
      (ArithmeticFunction.moebius (prime ^ index) : ℝ) *
        ((if prime ^ exponent / prime ^ index = 0 then 0 else 1 : ℕ) : ℝ)) =
    if prime ^ exponent = 1 then 1 else 0 at hConvolution
  rw [hRemoveZeta] at hConvolution
  simpa [pow_eq_one_iff, hPrime.ne_one] using hConvolution

lemma factoredZeta_mul_realCoprimeMoebiusCoefficient
    {modulus factorsProduct : ℕ}
    (hCoprime : modulus.Coprime factorsProduct)
    (hSquarefree : Squarefree factorsProduct) :
    factoredZetaCoefficient factorsProduct.primeFactors *
        realCoprimeMoebiusCoefficient modulus =
      realCoprimeMoebiusCoefficient (modulus * factorsProduct) := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
    _ ((factoredZetaCoefficient_isMultiplicative factorsProduct.primeFactors).mul
      (realCoprimeMoebiusCoefficient_isMultiplicative modulus))
    _ (realCoprimeMoebiusCoefficient_isMultiplicative
      (modulus * factorsProduct))).2
  intro prime exponent hPrime
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun left right =>
      factoredZetaCoefficient factorsProduct.primeFactors left *
        realCoprimeMoebiusCoefficient modulus right),
    Nat.divisors_prime_pow hPrime, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hRewriteQuotient :
      (∑ index ∈ range (exponent + 1),
          factoredZetaCoefficient factorsProduct.primeFactors (prime ^ index) *
            realCoprimeMoebiusCoefficient modulus
              (prime ^ exponent / prime ^ index)) =
        ∑ index ∈ range (exponent + 1),
          factoredZetaCoefficient factorsProduct.primeFactors (prime ^ index) *
            realCoprimeMoebiusCoefficient modulus
              (prime ^ (exponent - index)) := by
    apply Finset.sum_congr rfl
    intro index hIndex
    have hIndexLe : index ≤ exponent :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hIndex)
    have hQuotient :
        prime ^ exponent / prime ^ index = prime ^ (exponent - index) :=
      Nat.div_eq_of_eq_mul_left (pow_pos hPrime.pos _)
        (Nat.pow_sub_mul_pow prime hIndexLe).symm
    rw [hQuotient]
  rw [hRewriteQuotient]
  by_cases hPrimeDivides : prime ∣ factorsProduct
  · have hPrimeFactor : prime ∈ factorsProduct.primeFactors :=
      Nat.mem_primeFactors.mpr
        ⟨hPrime, hPrimeDivides, hSquarefree.ne_zero⟩
    have hModulusPrime : modulus.Coprime prime :=
      Nat.Coprime.of_dvd_right hPrimeDivides hCoprime
    have hLeft :
        (∑ index ∈ range (exponent + 1),
            factoredZetaCoefficient factorsProduct.primeFactors (prime ^ index) *
              realCoprimeMoebiusCoefficient modulus
                (prime ^ (exponent - index))) =
          if exponent = 0 then 1 else 0 := by
      calc
        _ = ∑ index ∈ range (exponent + 1),
            (ArithmeticFunction.moebius (prime ^ (exponent - index)) : ℝ) := by
          apply Finset.sum_congr rfl
          intro index hIndex
          rw [factoredZetaCoefficient_apply,
            if_pos ((prime_pow_mem_factoredNumbers_iff
              factorsProduct.primeFactors hPrime).mpr (Or.inr hPrimeFactor)),
            one_mul, realCoprimeMoebiusCoefficient_apply,
            if_pos (hModulusPrime.pow_right _)]
        _ = ∑ index ∈ range (exponent + 1),
            (ArithmeticFunction.moebius (prime ^ index) : ℝ) := by
          simpa using Finset.sum_range_reflect
            (fun index => (ArithmeticFunction.moebius (prime ^ index) : ℝ))
            (exponent + 1)
        _ = if exponent = 0 then 1 else 0 :=
          sum_moebius_prime_pow hPrime exponent
    rw [hLeft]
    by_cases hExponent : exponent = 0
    · subst exponent
      simp
    · have hExponentPositive : 0 < exponent := Nat.pos_of_ne_zero hExponent
      have hNotCoprimePrime : ¬(modulus * factorsProduct).Coprime prime := by
        intro hCoprimePrime
        exact (hPrime.coprime_iff_not_dvd.mp hCoprimePrime.symm)
          (dvd_mul_of_dvd_right hPrimeDivides modulus)
      have hNotCoprimePow :
          ¬(modulus * factorsProduct).Coprime (prime ^ exponent) := by
        intro hCoprimePow
        exact hNotCoprimePrime
          ((Nat.coprime_pow_right_iff hExponentPositive
            (modulus * factorsProduct) prime).mp hCoprimePow)
      rw [if_neg hExponent, realCoprimeMoebiusCoefficient_apply,
        if_neg hNotCoprimePow]
  · have hPrimeCoprimeFactors : factorsProduct.Coprime prime :=
      (hPrime.coprime_iff_not_dvd.mpr hPrimeDivides).symm
    have hFactorsPow : factorsProduct.Coprime (prime ^ exponent) :=
      hPrimeCoprimeFactors.pow_right exponent
    have hCoprimeIff :
        (modulus * factorsProduct).Coprime (prime ^ exponent) ↔
          modulus.Coprime (prime ^ exponent) := by
      rw [Nat.coprime_mul_iff_left, and_iff_left hFactorsPow]
    have hPrimeNotFactor : prime ∉ factorsProduct.primeFactors := by
      intro hPrimeFactor
      exact hPrimeDivides (Nat.dvd_of_mem_primeFactors hPrimeFactor)
    rw [Finset.sum_eq_single 0]
    · rw [factoredZetaCoefficient_apply,
        if_pos ((prime_pow_mem_factoredNumbers_iff
          factorsProduct.primeFactors hPrime).mpr (Or.inl rfl)),
        one_mul, realCoprimeMoebiusCoefficient_apply,
        realCoprimeMoebiusCoefficient_apply]
      simp only [Nat.sub_zero, hCoprimeIff]
    · intro index hIndex hIndexNe
      have hNotFactored :
          prime ^ index ∉ Nat.factoredNumbers factorsProduct.primeFactors := by
        rw [prime_pow_mem_factoredNumbers_iff
          factorsProduct.primeFactors hPrime]
        exact fun hIndexOrFactor => hIndexOrFactor.elim hIndexNe hPrimeNotFactor
      rw [factoredZetaCoefficient_apply,
        if_neg hNotFactored, zero_mul]
    · simp

end Submission.SieveSelbergVaryingModulus
