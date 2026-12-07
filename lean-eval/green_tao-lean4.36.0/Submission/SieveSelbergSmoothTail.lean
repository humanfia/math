import Submission.SieveSelbergTransformErrorMass

open scoped ArithmeticFunction.Moebius BigOperators Topology

namespace Submission.SieveSelbergSmoothTail

open Filter Finset
open Submission.SieveExpansion
open Submission.SieveSelbergDiagonal
open Submission.SieveSelbergEulerAsymptotic
open Submission.SieveSelbergEulerConvolution
open Submission.SieveSelbergEulerModel
open Submission.SieveSelbergSmoothMass

noncomputable def partialSmoothReciprocalMass
    (level wModulus : ℕ) : ℝ :=
  ∑ divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
    (divisor : ℝ)⁻¹ *
      factoredReciprocalPartialSum (level / divisor) divisor.primeFactors

noncomputable def coprimeReciprocalHarmonicMass
    (level wModulus : ℕ) : ℝ :=
  ∑ value ∈ (Icc 1 level).filter (fun value => wModulus.Coprime value),
    (value : ℝ)⁻¹

theorem partialSmoothReciprocalMass_eq_coprimeReciprocalHarmonicMass
    (level wModulus : ℕ) :
    partialSmoothReciprocalMass level wModulus =
      coprimeReciprocalHarmonicMass level wModulus := by
  classical
  let outerSupport :=
    wCoprimeSquarefreeDivisorSupport level wModulus
  let innerSupport := fun divisor : ℕ =>
    (Icc 1 (level / divisor)).filter
      (fun factor => factor ∈ Nat.factoredNumbers divisor.primeFactors)
  let pairSupport := outerSupport.sigma innerSupport
  let targetSupport :=
    (Icc 1 level).filter (fun value => wModulus.Coprime value)
  let productMap : (Sigma fun _ : ℕ => ℕ) → ℕ :=
    fun entry => entry.1 * entry.2
  have hReindex :
      (∑ entry ∈ pairSupport, (entry.1 * entry.2 : ℝ)⁻¹) =
        ∑ value ∈ targetSupport, (value : ℝ)⁻¹ := by
    apply Finset.sum_nbij productMap
    · intro entry hEntry
      rw [Finset.mem_sigma] at hEntry
      have hOuter :=
        mem_wCoprimeSquarefreeDivisorSupport.mp hEntry.1
      have hInner := Finset.mem_filter.mp hEntry.2
      have hDivisorPositive := (mem_divisorSupport.mp hOuter.1).1
      have hFactorInterval := Finset.mem_Icc.mp hInner.1
      obtain ⟨exponent, hFactorDvdPower⟩ :=
        (Nat.exists_dvd_pow_iff
          (Nat.zero_lt_one.trans_le hFactorInterval.1).ne'
          (Nat.zero_lt_one.trans_le hDivisorPositive).ne').mpr
            (Nat.primeFactors_subset_of_mem_factoredNumbers hInner.2)
      have hFactorCoprime : wModulus.Coprime entry.2 :=
        (hOuter.2.2.pow_right exponent).of_dvd_right hFactorDvdPower
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hDivisorPositive
        hFactorInterval.1, ?_⟩, ?_⟩
      · simpa [productMap, Nat.mul_comm] using
          (Nat.le_div_iff_mul_le hDivisorPositive).mp hFactorInterval.2
      · exact Nat.coprime_mul_iff_right.mpr ⟨hOuter.2.2, hFactorCoprime⟩
    · intro left hLeft right hRight hProduct
      change left.1 * left.2 = right.1 * right.2 at hProduct
      change left ∈ pairSupport at hLeft
      change right ∈ pairSupport at hRight
      rw [Finset.mem_sigma] at hLeft hRight
      have hLeftOuter :=
        mem_wCoprimeSquarefreeDivisorSupport.mp hLeft.1
      have hRightOuter :=
        mem_wCoprimeSquarefreeDivisorSupport.mp hRight.1
      have hLeftInner := Finset.mem_filter.mp hLeft.2
      have hRightInner := Finset.mem_filter.mp hRight.2
      have hLeftDivisorPositive : 0 < left.1 :=
        (mem_divisorSupport.mp hLeftOuter.1).1
      have hRightDivisorPositive : 0 < right.1 :=
        (mem_divisorSupport.mp hRightOuter.1).1
      have hLeftFactorPositive : 0 < left.2 :=
        (Finset.mem_Icc.mp hLeftInner.1).1
      have hRightFactorPositive : 0 < right.2 :=
        (Finset.mem_Icc.mp hRightInner.1).1
      have hLeftPrimeFactors :
          (left.1 * left.2).primeFactors = left.1.primeFactors := by
        rw [Nat.primeFactors_mul hLeftDivisorPositive.ne'
          hLeftFactorPositive.ne']
        exact Finset.union_eq_left.mpr
          (Nat.primeFactors_subset_of_mem_factoredNumbers hLeftInner.2)
      have hRightPrimeFactors :
          (right.1 * right.2).primeFactors = right.1.primeFactors := by
        rw [Nat.primeFactors_mul hRightDivisorPositive.ne'
          hRightFactorPositive.ne']
        exact Finset.union_eq_left.mpr
          (Nat.primeFactors_subset_of_mem_factoredNumbers hRightInner.2)
      have hDivisorPrimeFactors :
          left.1.primeFactors = right.1.primeFactors := by
        calc
          left.1.primeFactors =
              (left.1 * left.2).primeFactors := hLeftPrimeFactors.symm
          _ = (right.1 * right.2).primeFactors :=
            congrArg Nat.primeFactors hProduct
          _ = right.1.primeFactors := hRightPrimeFactors
      have hDivisor : left.1 = right.1 := by
        rw [← Nat.prod_primeFactors_of_squarefree hLeftOuter.2.1,
          hDivisorPrimeFactors,
          Nat.prod_primeFactors_of_squarefree hRightOuter.2.1]
      have hFactor : left.2 = right.2 := by
        rw [← hDivisor] at hProduct
        exact Nat.mul_left_cancel hLeftDivisorPositive hProduct
      exact Sigma.ext hDivisor (heq_of_eq hFactor)
    · intro value hValue
      change value ∈ targetSupport at hValue
      rw [Finset.mem_filter] at hValue
      let radical := ∏ prime ∈ value.primeFactors, prime
      let cofactor := value / radical
      have hValuePositive := (Finset.mem_Icc.mp hValue.1).1
      have hRadicalDvd : radical ∣ value := by
        exact Nat.prod_primeFactors_dvd value
      have hRadicalPositive : 0 < radical :=
        Nat.pos_of_dvd_of_pos hRadicalDvd hValuePositive
      have hRadicalPrimeFactors : radical.primeFactors = value.primeFactors :=
        Nat.primeFactors_prod_primeFactors value
      have hRadicalSquarefree : Squarefree radical := by
        unfold radical
        refine Finset.squarefree_prod_of_pairwise_isCoprime
          (fun first hFirst second hSecond hNe => ?_)
          (fun prime hPrime =>
            (Nat.prime_of_mem_primeFactors hPrime).squarefree)
        simp only [← Nat.coprime_iff_isRelPrime]
        exact (Nat.coprime_primes
          (Nat.prime_of_mem_primeFactors hFirst)
          (Nat.prime_of_mem_primeFactors hSecond)).mpr hNe
      have hRadicalCoprime : wModulus.Coprime radical :=
        hValue.2.of_dvd_right hRadicalDvd
      have hOuter : radical ∈ outerSupport := by
        apply mem_wCoprimeSquarefreeDivisorSupport.mpr
        exact ⟨mem_divisorSupport.mpr ⟨hRadicalPositive,
          (Nat.le_of_dvd hValuePositive hRadicalDvd).trans
            (Finset.mem_Icc.mp hValue.1).2⟩,
          hRadicalSquarefree, hRadicalCoprime⟩
      have hCofactorPositive : 0 < cofactor :=
        Nat.div_pos (Nat.le_of_dvd hValuePositive hRadicalDvd)
          hRadicalPositive
      have hValueFactored :
          value ∈ Nat.factoredNumbers value.primeFactors :=
        Nat.mem_factoredNumbers_of_primeFactors_subset
          (Nat.zero_lt_one.trans_le hValuePositive).ne' (by simp)
      have hCofactorFactored :
          cofactor ∈ Nat.factoredNumbers radical.primeFactors := by
        rw [hRadicalPrimeFactors]
        exact Nat.mem_factoredNumbers_of_dvd hValueFactored
          (Nat.div_dvd_of_dvd hRadicalDvd)
      have hInner : cofactor ∈ innerSupport radical := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_Icc.mpr ⟨hCofactorPositive,
          Nat.div_le_div_right (Finset.mem_Icc.mp hValue.1).2⟩,
          hCofactorFactored⟩
      refine ⟨⟨radical, cofactor⟩, Finset.mem_sigma.mpr ⟨hOuter, hInner⟩, ?_⟩
      exact Nat.mul_div_cancel' hRadicalDvd
    · intro entry hEntry
      change (entry.1 * entry.2 : ℝ)⁻¹ =
        ((productMap entry : ℕ) : ℝ)⁻¹
      simp [productMap, Nat.cast_mul]
  calc
    partialSmoothReciprocalMass level wModulus =
        ∑ divisor ∈ outerSupport,
          (divisor : ℝ)⁻¹ *
            ∑ factor ∈ innerSupport divisor, (factor : ℝ)⁻¹ := by
      rfl
    _ = ∑ entry ∈ pairSupport, (entry.1 * entry.2 : ℝ)⁻¹ := by
      calc
        _ = ∑ divisor ∈ outerSupport,
            ∑ factor ∈ innerSupport divisor,
              (divisor : ℝ)⁻¹ * (factor : ℝ)⁻¹ := by
          apply Finset.sum_congr rfl
          intro divisor hDivisor
          rw [Finset.mul_sum]
        _ = _ := by
          rw [Finset.sum_sigma']
          apply Finset.sum_congr rfl
          intro entry hEntry
          rw [mul_inv]
    _ = ∑ value ∈ targetSupport, (value : ℝ)⁻¹ := hReindex
    _ = coprimeReciprocalHarmonicMass level wModulus := by
      rfl

lemma sum_moebius_gcd_divisors_eq_coprimeIndicator
    {wModulus value : ℕ} (hW : 0 < wModulus) (_hValue : 0 < value) :
    (∑ divisor ∈ (wModulus.gcd value).divisors,
        (ArithmeticFunction.moebius divisor : ℝ)) =
      if wModulus.Coprime value then 1 else 0 := by
  have hGcdPositive : 0 < wModulus.gcd value :=
    Nat.gcd_pos_of_pos_left value hW
  have hConvolution := congrArg
    (fun function : ArithmeticFunction ℝ =>
      function (wModulus.gcd value))
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  rw [ArithmeticFunction.mul_apply] at hConvolution
  calc
    (∑ divisor ∈ (wModulus.gcd value).divisors,
        (ArithmeticFunction.moebius divisor : ℝ)) =
        ∑ divisor ∈ (wModulus.gcd value).divisors,
          (ArithmeticFunction.moebius divisor : ℝ) *
            ((ArithmeticFunction.zeta : ArithmeticFunction ℝ)
              (wModulus.gcd value / divisor)) := by
      apply Finset.sum_congr rfl
      intro divisor hDivisor
      have hDivisorData := Nat.mem_divisors.mp hDivisor
      have hDivisorPositive :=
        Nat.pos_of_dvd_of_pos hDivisorData.1 hGcdPositive
      have hQuotientPositive : 0 < wModulus.gcd value / divisor :=
        Nat.div_pos (Nat.le_of_dvd hGcdPositive hDivisorData.1)
          hDivisorPositive
      simp only [ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply_ne hQuotientPositive.ne',
        Nat.cast_one, mul_one]
    _ = ∑ pair ∈ (wModulus.gcd value).divisorsAntidiagonal,
          (ArithmeticFunction.moebius pair.1 : ℝ) *
            ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) pair.2) := by
      exact (Nat.sum_divisorsAntidiagonal (fun left right =>
        (ArithmeticFunction.moebius left : ℝ) *
          ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) right))).symm
    _ = (1 : ArithmeticFunction ℝ) (wModulus.gcd value) := hConvolution
    _ = if wModulus.Coprime value then 1 else 0 := by
      simp [ArithmeticFunction.one_apply, Nat.coprime_iff_gcd_eq_one]

lemma sum_reciprocals_multiples
    (level : ℕ) {divisor : ℕ} (hDivisor : 0 < divisor) :
    (∑ value ∈ (Icc 1 level).filter (fun value => divisor ∣ value),
        (value : ℝ)⁻¹) =
      (divisor : ℝ)⁻¹ * (harmonic (level / divisor) : ℝ) := by
  let multiplierSupport := Icc 1 (level / divisor)
  let multipleSupport :=
    (Icc 1 level).filter (fun value => divisor ∣ value)
  let multiply : ℕ → ℕ := fun multiplier => divisor * multiplier
  have hReindex :
      (∑ multiplier ∈ multiplierSupport,
          ((divisor * multiplier : ℕ) : ℝ)⁻¹) =
        ∑ value ∈ multipleSupport, (value : ℝ)⁻¹ := by
    apply Finset.sum_nbij multiply
    · intro multiplier hMultiplier
      have hInterval := Finset.mem_Icc.mp hMultiplier
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hDivisor hInterval.1,
        (by simpa [multiply, Nat.mul_comm] using
          (Nat.le_div_iff_mul_le hDivisor).mp hInterval.2)⟩,
        dvd_mul_right _ _⟩
    · intro left hLeft right hRight hEqual
      exact Nat.mul_left_cancel hDivisor hEqual
    · intro value hValue
      change value ∈ multipleSupport at hValue
      have hData := Finset.mem_filter.mp hValue
      have hInterval := Finset.mem_Icc.mp hData.1
      have hMultiplierPositive : 0 < value / divisor :=
        Nat.div_pos (Nat.le_of_dvd hInterval.1 hData.2) hDivisor
      refine ⟨value / divisor, Finset.mem_Icc.mpr
        ⟨hMultiplierPositive, Nat.div_le_div_right hInterval.2⟩, ?_⟩
      exact Nat.mul_div_cancel' hData.2
    · intro multiplier hMultiplier
      rfl
  rw [← hReindex]
  calc
    (∑ multiplier ∈ multiplierSupport,
        ((divisor * multiplier : ℕ) : ℝ)⁻¹) =
        (divisor : ℝ)⁻¹ *
          ∑ multiplier ∈ multiplierSupport, (multiplier : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro multiplier hMultiplier
      rw [Nat.cast_mul, mul_inv]
    _ = (divisor : ℝ)⁻¹ * (harmonic (level / divisor) : ℝ) := by
      congr 1
      have hHarmonic := harmonic_eq_sum_Icc (n := level / divisor)
      have hCast := congrArg (algebraMap ℚ ℝ) hHarmonic
      simpa [multiplierSupport] using hCast.symm

noncomputable def coprimeMoebiusHarmonicSum
    (level wModulus : ℕ) : ℝ :=
  ∑ divisor ∈ wModulus.divisors,
    (ArithmeticFunction.moebius divisor : ℝ) / divisor *
      (harmonic (level / divisor) : ℝ)

theorem coprimeReciprocalHarmonicMass_eq_moebiusHarmonicSum
    {wModulus : ℕ} (hW : 0 < wModulus) (level : ℕ) :
    coprimeReciprocalHarmonicMass level wModulus =
      coprimeMoebiusHarmonicSum level wModulus := by
  classical
  calc
    coprimeReciprocalHarmonicMass level wModulus =
        ∑ value ∈ Icc 1 level,
          (value : ℝ)⁻¹ *
            (if wModulus.Coprime value then 1 else 0) := by
      unfold coprimeReciprocalHarmonicMass
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro value hValue
      split_ifs <;> simp_all
    _ = ∑ value ∈ Icc 1 level,
          (value : ℝ)⁻¹ *
            ∑ divisor ∈ (wModulus.gcd value).divisors,
              (ArithmeticFunction.moebius divisor : ℝ) := by
      apply Finset.sum_congr rfl
      intro value hValue
      rw [sum_moebius_gcd_divisors_eq_coprimeIndicator hW
        (Finset.mem_Icc.mp hValue).1]
    _ = ∑ value ∈ Icc 1 level,
          ∑ divisor ∈ wModulus.divisors,
            if divisor ∣ value then
              (value : ℝ)⁻¹ *
                (ArithmeticFunction.moebius divisor : ℝ)
            else 0 := by
      apply Finset.sum_congr rfl
      intro value hValue
      have hValuePositive := (Finset.mem_Icc.mp hValue).1
      have hGcdPositive : 0 < wModulus.gcd value :=
        Nat.gcd_pos_of_pos_left value hW
      have hDivisors :
          (wModulus.gcd value).divisors =
            wModulus.divisors.filter (fun divisor => divisor ∣ value) := by
        ext divisor
        simp [Nat.mem_divisors, Nat.dvd_gcd_iff,
          hGcdPositive.ne', hW.ne', and_comm]
      rw [hDivisors, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro divisor hDivisor
      by_cases hDvd : divisor ∣ value <;> simp [hDvd]
    _ = ∑ divisor ∈ wModulus.divisors,
          ∑ value ∈ Icc 1 level,
            if divisor ∣ value then
              (value : ℝ)⁻¹ *
                (ArithmeticFunction.moebius divisor : ℝ)
            else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ divisor ∈ wModulus.divisors,
          (ArithmeticFunction.moebius divisor : ℝ) *
            ∑ value ∈ (Icc 1 level).filter (fun value => divisor ∣ value),
              (value : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro divisor hDivisor
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro value hValue
      by_cases hDvd : divisor ∣ value <;> simp [hDvd, mul_comm]
    _ = ∑ divisor ∈ wModulus.divisors,
          (ArithmeticFunction.moebius divisor : ℝ) *
            ((divisor : ℝ)⁻¹ *
              (harmonic (level / divisor) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro divisor hDivisor
      rw [sum_reciprocals_multiples level
        (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hDivisor).1 hW)]
    _ = coprimeMoebiusHarmonicSum level wModulus := by
      unfold coprimeMoebiusHarmonicSum
      apply Finset.sum_congr rfl
      intro divisor hDivisor
      ring

theorem sum_moebius_div_divisors_eq_totientRatio
    {wModulus : ℕ} (hW : 0 < wModulus) :
    (∑ divisor ∈ wModulus.divisors,
        (ArithmeticFunction.moebius divisor : ℝ) / divisor) =
      (Nat.totient wModulus : ℝ) / wModulus := by
  classical
  let radical := ∏ prime ∈ wModulus.primeFactors, prime
  have hRadicalDvd : radical ∣ wModulus := by
    exact Nat.prod_primeFactors_dvd wModulus
  have hRadicalPositive : 0 < radical :=
    Nat.pos_of_dvd_of_pos hRadicalDvd hW
  have hRadicalPrimeFactors :
      radical.primeFactors = wModulus.primeFactors :=
    Nat.primeFactors_prod_primeFactors wModulus
  have hRadicalSquarefree : Squarefree radical := by
    unfold radical
    refine Finset.squarefree_prod_of_pairwise_isCoprime
      (fun first hFirst second hSecond hNe => ?_)
      (fun prime hPrime =>
        (Nat.prime_of_mem_primeFactors hPrime).squarefree)
    simp only [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors hFirst)
      (Nat.prime_of_mem_primeFactors hSecond)).mpr hNe
  have hRadicalDivisorsSubset : radical.divisors ⊆ wModulus.divisors := by
    intro divisor hDivisor
    have hData := Nat.mem_divisors.mp hDivisor
    exact Nat.mem_divisors.mpr
      ⟨hData.1.trans hRadicalDvd, hW.ne'⟩
  have hRestrict :
      (∑ divisor ∈ wModulus.divisors,
          (ArithmeticFunction.moebius divisor : ℝ) / divisor) =
        ∑ divisor ∈ radical.divisors,
          (ArithmeticFunction.moebius divisor : ℝ) / divisor := by
    symm
    apply Finset.sum_subset hRadicalDivisorsSubset
    intro divisor hDivisorW hNotRadical
    have hDivisorData := Nat.mem_divisors.mp hDivisorW
    have hNotSquarefree : ¬Squarefree divisor := by
      intro hSquarefree
      apply hNotRadical
      apply Nat.mem_divisors.mpr
      refine ⟨?_, hRadicalPositive.ne'⟩
      calc
        divisor = ∏ prime ∈ divisor.primeFactors, prime :=
          (Nat.prod_primeFactors_of_squarefree hSquarefree).symm
        _ ∣ radical := (Nat.prod_primeFactors_dvd_iff
          hRadicalPositive.ne').mpr (by
            rw [hRadicalPrimeFactors]
            exact Nat.primeFactors_mono hDivisorData.1 hW.ne')
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hNotSquarefree]
    simp
  have hEuler :=
    ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree
      (reciprocalScale (ArithmeticFunction.zeta : ArithmeticFunction ℝ))
      (reciprocalScale_isMultiplicative
        ArithmeticFunction.isMultiplicative_zeta.natCast)
      hRadicalSquarefree
  have hRadicalSum :
      (∑ divisor ∈ radical.divisors,
          (ArithmeticFunction.moebius divisor : ℝ) / divisor) =
        ∏ prime ∈ wModulus.primeFactors, (1 - (prime : ℝ)⁻¹) := by
    rw [← hRadicalPrimeFactors]
    calc
      (∑ divisor ∈ radical.divisors,
          (ArithmeticFunction.moebius divisor : ℝ) / divisor) =
          ∑ divisor ∈ radical.divisors,
            (ArithmeticFunction.moebius divisor : ℝ) *
              reciprocalScale
                (ArithmeticFunction.zeta : ArithmeticFunction ℝ) divisor := by
        apply Finset.sum_congr rfl
        intro divisor hDivisor
        have hDivisorData := Nat.mem_divisors.mp hDivisor
        have hDivisorPositive :=
          Nat.pos_of_dvd_of_pos hDivisorData.1 hRadicalPositive
        rw [reciprocalScale_apply]
        simp only [ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply_ne hDivisorPositive.ne',
          Nat.cast_one, div_eq_mul_inv, one_mul]
      _ = ∏ prime ∈ radical.primeFactors,
          (1 - reciprocalScale
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ) prime) :=
        hEuler.symm
      _ = ∏ prime ∈ radical.primeFactors, (1 - (prime : ℝ)⁻¹) := by
        apply Finset.prod_congr rfl
        intro prime hPrime
        have hPrimeData := Nat.prime_of_mem_primeFactors hPrime
        rw [reciprocalScale_apply]
        simp only [ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply_ne hPrimeData.ne_zero,
          Nat.cast_one, one_div]
  rw [hRestrict, hRadicalSum]
  have hTotient := real_totient_eq_mul_primeFactors wModulus
  have hWReal : (wModulus : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  rw [hTotient]
  field_simp

theorem tendsto_coprimeReciprocalHarmonicMass_div_log
    {wModulus : ℕ} (hW : 0 < wModulus) :
    Tendsto
      (fun level : ℕ =>
        coprimeReciprocalHarmonicMass level wModulus / Real.log level)
      atTop (𝓝 ((Nat.totient wModulus : ℝ) / wModulus)) := by
  have hLimit :
      Tendsto
        (fun level : ℕ =>
          ∑ divisor ∈ wModulus.divisors,
            ((ArithmeticFunction.moebius divisor : ℝ) / divisor) *
              ((harmonic (level / divisor) : ℝ) / Real.log level))
        atTop
        (𝓝 (∑ divisor ∈ wModulus.divisors,
          (ArithmeticFunction.moebius divisor : ℝ) / divisor)) := by
    apply tendsto_finsetSum
    intro divisor hDivisor
    have hDivisorPositive :=
      Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hDivisor).1 hW
    simpa using
      (tendsto_harmonic_natDiv_div_log hDivisorPositive).const_mul
        ((ArithmeticFunction.moebius divisor : ℝ) / divisor)
  rw [sum_moebius_div_divisors_eq_totientRatio hW] at hLimit
  apply hLimit.congr'
  exact Eventually.of_forall fun level => by
    change (∑ divisor ∈ wModulus.divisors,
        ((ArithmeticFunction.moebius divisor : ℝ) / divisor) *
          ((harmonic (level / divisor) : ℝ) / Real.log level)) =
      coprimeReciprocalHarmonicMass level wModulus / Real.log level
    rw [coprimeReciprocalHarmonicMass_eq_moebiusHarmonicSum hW,
      coprimeMoebiusHarmonicSum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro divisor hDivisor
    ring

noncomputable def smoothReciprocalTailMass
    (level wModulus : ℕ) : ℝ :=
  ∑ divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
    (divisor : ℝ)⁻¹ *
      (factoredReciprocalMass divisor.primeFactors -
        factoredReciprocalPartialSum (level / divisor)
          divisor.primeFactors)

lemma smoothReciprocalTailMass_nonnegative
    (level wModulus : ℕ) :
    0 ≤ smoothReciprocalTailMass level wModulus := by
  unfold smoothReciprocalTailMass
  apply Finset.sum_nonneg
  intro divisor hDivisor
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg divisor))
    (sub_nonneg.mpr (factoredReciprocalPartialSum_le_mass
      (level / divisor) divisor.primeFactors))

lemma weighted_factoredReciprocalMass_eq_eulerSum
    (level wModulus : ℕ) :
    (∑ divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
        (divisor : ℝ)⁻¹ *
          factoredReciprocalMass divisor.primeFactors) =
      coprimeSquarefreeTotientReciprocalSum level wModulus := by
  unfold coprimeSquarefreeTotientReciprocalSum
  apply Finset.sum_congr rfl
  intro divisor hDivisor
  have hDivisorPositive :=
    (mem_divisorSupport.mp
      (mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor).1).1
  rw [factoredReciprocalMass_primeFactors hDivisorPositive]
  have hDivisorReal : (divisor : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.zero_lt_one.trans_le hDivisorPositive).ne'
  have hTotientReal : (Nat.totient divisor : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (Nat.ne_of_gt (Nat.totient_pos.mpr hDivisorPositive))
  field_simp

theorem smoothReciprocalTailMass_eq_model_sub_coprimeMass
    (level wModulus : ℕ) :
    smoothReciprocalTailMass level wModulus =
      coprimeSquarefreeTotientReciprocalSum level wModulus -
        coprimeReciprocalHarmonicMass level wModulus := by
  calc
    smoothReciprocalTailMass level wModulus =
        (∑ divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
            (divisor : ℝ)⁻¹ *
              factoredReciprocalMass divisor.primeFactors) -
          partialSmoothReciprocalMass level wModulus := by
      unfold smoothReciprocalTailMass partialSmoothReciprocalMass
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro divisor hDivisor
      ring
    _ = coprimeSquarefreeTotientReciprocalSum level wModulus -
          partialSmoothReciprocalMass level wModulus := by
      rw [weighted_factoredReciprocalMass_eq_eulerSum]
    _ = coprimeSquarefreeTotientReciprocalSum level wModulus -
          coprimeReciprocalHarmonicMass level wModulus := by
      rw [partialSmoothReciprocalMass_eq_coprimeReciprocalHarmonicMass]

theorem tendsto_smoothReciprocalTailMass_div_log
    {wModulus : ℕ} (hW : 0 < wModulus) :
    Tendsto
      (fun level : ℕ =>
        smoothReciprocalTailMass level wModulus / Real.log level)
      atTop (𝓝 0) := by
  have hDifference :
      Tendsto
        (fun level : ℕ =>
          coprimeSquarefreeTotientReciprocalSum level wModulus /
              Real.log level -
            coprimeReciprocalHarmonicMass level wModulus /
              Real.log level)
        atTop (𝓝 0) := by
    simpa using
      (tendsto_coprimeSquarefreeTotientReciprocalSum_div_log hW).sub
        (tendsto_coprimeReciprocalHarmonicMass_div_log hW)
  apply hDifference.congr'
  exact Eventually.of_forall fun level => by
    change coprimeSquarefreeTotientReciprocalSum level wModulus /
          Real.log level -
        coprimeReciprocalHarmonicMass level wModulus / Real.log level =
      smoothReciprocalTailMass level wModulus / Real.log level
    rw [smoothReciprocalTailMass_eq_model_sub_coprimeMass]
    ring

end Submission.SieveSelbergSmoothTail
