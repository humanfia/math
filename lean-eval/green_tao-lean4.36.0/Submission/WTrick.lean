import Submission.RelativeSzemeredi
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial

open scoped BigOperators Nat

namespace Submission.WTrick

open Finset

def wParameter (cutoff : ℕ) : ℕ := primorial cutoff

lemma wParameter_pos (cutoff : ℕ) : 0 < wParameter cutoff := by
  exact primorial_pos cutoff

lemma one_le_wParameter (cutoff : ℕ) : 1 ≤ wParameter cutoff :=
  wParameter_pos cutoff

lemma prime_dvd_wParameter {prime cutoff : ℕ} (hPrime : prime.Prime)
    (hPrimeCutoff : prime ≤ cutoff) : prime ∣ wParameter cutoff := by
  exact hPrime.dvd_primorial_iff.2 hPrimeCutoff

lemma coprime_wMul_add (cutoff residue value : ℕ)
    (hCoprime : residue.Coprime (wParameter cutoff)) :
    (wParameter cutoff * value + residue).Coprime (wParameter cutoff) := by
  rw [Nat.add_comm]
  exact (Nat.coprime_add_mul_left_left residue (wParameter cutoff) value).2 hCoprime

noncomputable def primeLogWeight (value : ℕ) : ℝ :=
  if value.Prime then Real.log value else 0

lemma primeLogWeight_nonnegative (value : ℕ) : 0 ≤ primeLogWeight value := by
  by_cases hPrime : value.Prime
  · simp only [primeLogWeight, if_pos hPrime]
    exact Real.log_nonneg (by exact_mod_cast hPrime.one_le)
  · simp [primeLogWeight, hPrime]

lemma primeLogWeight_eq_log {value : ℕ} (hPrime : value.Prime) :
    primeLogWeight value = Real.log value := by
  simp [primeLogWeight, hPrime]

lemma sum_primeLogWeight_range (bound : ℕ) :
    ∑ value ∈ Finset.range (bound + 1), primeLogWeight value = Chebyshev.theta bound := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]
  simp [primeLogWeight]

lemma log_le_two_sqrt {value : ℝ} (hValue : 0 < value) :
    Real.log value ≤ 2 * Real.sqrt value := by
  have hSqrt : 0 < Real.sqrt value := Real.sqrt_pos.2 hValue
  have hLogSqrt := Real.log_le_sub_one_of_pos hSqrt
  have hIdentity := Real.log_sqrt hValue.le
  nlinarith

lemma log_natSucc_le_four_sqrt {value : ℕ} (hValue : 1 ≤ value) :
    Real.log (value + 1) ≤ 4 * Real.sqrt value := by
  have hSuccReal : (0 : ℝ) < value + 1 := by positivity
  have hLog := log_le_two_sqrt hSuccReal
  have hValueReal : (0 : ℝ) ≤ value := by positivity
  have hSuccNonnegative : (0 : ℝ) ≤ value + 1 := by positivity
  have hSqrtValue := Real.sq_sqrt hValueReal
  have hSqrtSucc := Real.sq_sqrt hSuccNonnegative
  have hSqrtValueNonnegative := Real.sqrt_nonneg (value : ℝ)
  have hSqrtSuccNonnegative := Real.sqrt_nonneg ((value : ℝ) + 1)
  have hCast : (1 : ℝ) ≤ value := by exact_mod_cast hValue
  have hSqrtBound : Real.sqrt ((value : ℝ) + 1) ≤ 2 * Real.sqrt value := by
    nlinarith
  exact hLog.trans (by nlinarith)

noncomputable def psiThetaConstant : ℝ :=
  Classical.choose Chebyshev.psi_sub_theta_le_mul_sqrt

lemma psi_sub_theta_le (value : ℝ) :
    Chebyshev.psi value - Chebyshev.theta value ≤ psiThetaConstant * Real.sqrt value := by
  exact (Classical.choose_spec Chebyshev.psi_sub_theta_le_mul_sqrt) value

noncomputable def thetaErrorConstant : ℝ :=
  max (psiThetaConstant) 0 + 4

lemma thetaErrorConstant_pos : 0 < thetaErrorConstant := by
  unfold thetaErrorConstant
  linarith [le_max_right (psiThetaConstant) 0]

lemma theta_linear_error_bound (value : ℕ) (hValue : 1 ≤ value) :
    (value : ℝ) * Real.log 2 - thetaErrorConstant * Real.sqrt value ≤
      Chebyshev.theta value := by
  have hPsi := Chebyshev.psi_ge value
  have hDifference := psi_sub_theta_le (value : ℝ)
  have hLog := log_natSucc_le_four_sqrt hValue
  have hConstant : psiThetaConstant + 4 ≤ thetaErrorConstant := by
    unfold thetaErrorConstant
    linarith [le_max_left psiThetaConstant 0]
  nlinarith [Real.sqrt_nonneg (value : ℝ)]

noncomputable def thetaLinearScale : ℝ :=
  2 * thetaErrorConstant / Real.log 2

lemma thetaLinearScale_pos : 0 < thetaLinearScale := by
  exact div_pos (mul_pos (by norm_num) thetaErrorConstant_pos) (Real.log_pos one_lt_two)

noncomputable def thetaLinearThreshold : ℕ :=
  max 1 ⌈thetaLinearScale ^ 2⌉₊

lemma thetaLinearScale_sq_le {value : ℕ} (hThreshold : thetaLinearThreshold ≤ value) :
    thetaLinearScale ^ 2 ≤ value := by
  have hCeil : ⌈thetaLinearScale ^ 2⌉₊ ≤ value :=
    (le_max_right 1 _).trans hThreshold
  exact (Nat.le_ceil _).trans (by exact_mod_cast hCeil)

theorem theta_ge_half_mul (value : ℕ) (hThreshold : thetaLinearThreshold ≤ value) :
    (Real.log 2 / 2) * value ≤ Chebyshev.theta value := by
  have hValue : 1 ≤ value := (le_max_left 1 _).trans hThreshold
  have hScaleSquare := thetaLinearScale_sq_le hThreshold
  have hValueReal : (0 : ℝ) ≤ value := by positivity
  have hSqrtSquare := Real.sq_sqrt hValueReal
  have hScaleNonnegative := thetaLinearScale_pos.le
  have hSqrtNonnegative := Real.sqrt_nonneg (value : ℝ)
  have hScaleSqrt : thetaLinearScale ≤ Real.sqrt value := by nlinarith
  have hScaleIdentity : thetaLinearScale * Real.log 2 = 2 * thetaErrorConstant := by
    unfold thetaLinearScale
    field_simp [ne_of_gt (Real.log_pos one_lt_two)]
  have hTwiceError : 2 * thetaErrorConstant * Real.sqrt value ≤
      Real.log 2 * value := by
    calc
      2 * thetaErrorConstant * Real.sqrt value =
          thetaLinearScale * (Real.log 2 * Real.sqrt value) := by
        rw [← hScaleIdentity]
        ring
      _ ≤ Real.sqrt value * (Real.log 2 * Real.sqrt value) :=
        mul_le_mul_of_nonneg_right hScaleSqrt
          (mul_nonneg (Real.log_pos one_lt_two).le hSqrtNonnegative)
      _ = Real.log 2 * Real.sqrt value ^ 2 := by ring
      _ = Real.log 2 * value := by rw [hSqrtSquare]
  have hError : thetaErrorConstant * Real.sqrt value ≤
      (Real.log 2 / 2) * value := by linarith
  exact (by nlinarith [theta_linear_error_bound value hValue] :
    (Real.log 2 / 2) * value ≤ Chebyshev.theta value)

def reducedResidues (modulus : ℕ) : Finset ℕ :=
  (Finset.range modulus).filter fun residue => modulus.Coprime residue

@[simp] lemma mem_reducedResidues {modulus residue : ℕ} :
    residue ∈ reducedResidues modulus ↔ residue < modulus ∧ modulus.Coprime residue := by
  simp [reducedResidues]

lemma card_reducedResidues (modulus : ℕ) :
    (reducedResidues modulus).card = Nat.totient modulus := by
  rfl

noncomputable def residuePrimeLogSum (modulus count residue : ℕ) : ℝ :=
  ∑ value ∈ Finset.range count, primeLogWeight (modulus * value + residue)

noncomputable def totalReducedPrimeLogSum (modulus count : ℕ) : ℝ :=
  ∑ residue ∈ reducedResidues modulus, residuePrimeLogSum modulus count residue

def representedValues (modulus count : ℕ) : Finset ℕ :=
  ((reducedResidues modulus) ×ˢ (Finset.range count)).image fun pair =>
    modulus * pair.2 + pair.1

lemma residueValue_injectiveOn {modulus count : ℕ} (hModulus : 0 < modulus) :
    Set.InjOn (fun pair : ℕ × ℕ => modulus * pair.2 + pair.1)
      (↑((reducedResidues modulus) ×ˢ (Finset.range count)) : Set (ℕ × ℕ)) := by
  rintro ⟨firstResidue, firstValue⟩ hFirst ⟨secondResidue, secondValue⟩ hSecond hEqual
  have hFirstResidue := (Finset.mem_product.mp hFirst).1
  have hSecondResidue := (Finset.mem_product.mp hSecond).1
  have hFirstLt := (mem_reducedResidues.mp hFirstResidue).1
  have hSecondLt := (mem_reducedResidues.mp hSecondResidue).1
  have hRemainders := congrArg (fun value => value % modulus) hEqual
  have hResidues : firstResidue = secondResidue := by
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hFirstLt, Nat.mod_eq_of_lt hSecondLt,
      hModulus.ne'] using hRemainders
  subst secondResidue
  have hProducts : modulus * firstValue = modulus * secondValue :=
    Nat.add_right_cancel hEqual
  exact Prod.ext rfl (Nat.mul_left_cancel hModulus hProducts)

lemma sum_representedValues (modulus count : ℕ) (hModulus : 0 < modulus) :
    ∑ value ∈ representedValues modulus count, primeLogWeight value =
      totalReducedPrimeLogSum modulus count := by
  rw [representedValues, Finset.sum_image (residueValue_injectiveOn hModulus)]
  rw [Finset.sum_product]
  rfl

lemma primesInterval_subset_representedValues {modulus count : ℕ}
    (hModulus : 0 < modulus) (hCount : 1 ≤ count) :
    Nat.primesLE (modulus * (count - 1)) \ Nat.primesLE modulus ⊆
      representedValues modulus count := by
  intro prime hPrimeInterval
  have hPrimeLarge := Finset.mem_sdiff.mp hPrimeInterval
  have hPrimeData := Nat.mem_primesLE.mp hPrimeLarge.1
  have hPrime : prime.Prime := hPrimeData.2
  have hModulusPrime : modulus < prime := by
    by_contra hNot
    exact hPrimeLarge.2 (Nat.mem_primesLE.mpr ⟨by omega, hPrime⟩)
  have hNotDvd : ¬prime ∣ modulus := by
    intro hDvd
    exact (not_le_of_gt hModulusPrime) (Nat.le_of_dvd hModulus hDvd)
  have hPrimeCoprime : prime.Coprime modulus := hPrime.coprime_iff_not_dvd.2 hNotDvd
  have hResidueCoprime : modulus.Coprime (prime % modulus) := by
    change modulus.gcd (prime % modulus) = 1
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact hPrimeCoprime.symm
  have hPrimeProductLt : prime < modulus * count := calc
    prime ≤ modulus * (count - 1) := hPrimeData.1
    _ < modulus * count := (Nat.mul_lt_mul_left hModulus).2 (by omega)
  have hQuotientLt : prime / modulus < count := by
    apply (Nat.div_lt_iff_lt_mul hModulus).2
    simpa [Nat.mul_comm] using hPrimeProductLt
  rw [representedValues, Finset.mem_image]
  refine ⟨(prime % modulus, prime / modulus), ?_, ?_⟩
  · exact Finset.mem_product.mpr
      ⟨mem_reducedResidues.mpr ⟨Nat.mod_lt _ hModulus, hResidueCoprime⟩,
        Finset.mem_range.mpr hQuotientLt⟩
  · exact Nat.div_add_mod prime modulus

lemma theta_sub_le_totalReducedPrimeLogSum {modulus count : ℕ}
    (hModulus : 0 < modulus) (hCount : 1 ≤ count) :
    Chebyshev.theta (modulus * (count - 1) : ℕ) - Chebyshev.theta modulus ≤
      totalReducedPrimeLogSum modulus count := by
  let upperPrimes := Nat.primesLE (modulus * (count - 1))
  let lowerPrimes := Nat.primesLE modulus
  have hBounds : modulus ≤ modulus * (count - 1) ∨ modulus * (count - 1) ≤ modulus :=
    le_total _ _
  by_cases hTwo : 2 ≤ count
  · have hModulusBound : modulus ≤ modulus * (count - 1) := by
      nth_rw 1 [← Nat.mul_one modulus]
      exact Nat.mul_le_mul_left modulus (by omega)
    have hPrimeSubset : lowerPrimes ⊆ upperPrimes :=
      Nat.primesLE_mono hModulusBound
    have hDifference :
        (∑ prime ∈ upperPrimes \ lowerPrimes, primeLogWeight prime) =
          Chebyshev.theta (modulus * (count - 1) : ℕ) - Chebyshev.theta modulus := by
      calc
        (∑ prime ∈ upperPrimes \ lowerPrimes, primeLogWeight prime) =
            ∑ prime ∈ upperPrimes \ lowerPrimes, Real.log prime := by
          apply Finset.sum_congr rfl
          intro prime hPrime
          exact primeLogWeight_eq_log
            (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hPrime).1)
        _ = (∑ prime ∈ upperPrimes, Real.log prime) -
            ∑ prime ∈ lowerPrimes, Real.log prime :=
          Finset.sum_sdiff_eq_sub hPrimeSubset
        _ = Chebyshev.theta (modulus * (count - 1) : ℕ) -
            Chebyshev.theta modulus := by
          rw [← Chebyshev.theta_eq_sum_primesLE_log (modulus * (count - 1)),
            ← Chebyshev.theta_eq_sum_primesLE_log modulus]
    rw [← hDifference, ← sum_representedValues modulus count hModulus]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (primesInterval_subset_representedValues hModulus hCount)
      (fun value _hValue _hOutside => primeLogWeight_nonnegative value)
  · have hCountOne : count = 1 := by omega
    subst count
    have hTotalNonnegative : 0 ≤ totalReducedPrimeLogSum modulus 1 := by
      apply Finset.sum_nonneg
      intro residue _hResidue
      apply Finset.sum_nonneg
      intro value _hValue
      exact primeLogWeight_nonnegative (modulus * value + residue)
    have hThetaNonnegative := Chebyshev.theta_nonneg (modulus : ℝ)
    simpa [Chebyshev.theta_zero] using
      (le_trans (neg_nonpos.mpr hThetaNonnegative) hTotalNonnegative)

noncomputable def primeDensityThreshold (modulus : ℕ) : ℕ :=
  max (thetaLinearThreshold + 1)
    ⌈2 + 4 * Chebyshev.theta modulus / (Real.log 2 * modulus)⌉₊ + 1

lemma totalReducedPrimeLogSum_lower {modulus count : ℕ}
    (hModulus : 0 < modulus) (hThreshold : primeDensityThreshold modulus ≤ count) :
    (Real.log 2 / 4) * modulus * count ≤ totalReducedPrimeLogSum modulus count := by
  let upper := modulus * (count - 1)
  have hStrict : max (thetaLinearThreshold + 1)
      ⌈2 + 4 * Chebyshev.theta modulus / (Real.log 2 * modulus)⌉₊ < count := by
    simpa [primeDensityThreshold] using hThreshold
  have hCount : 2 ≤ count := by
    have hBase : thetaLinearThreshold + 1 < count :=
      (le_max_left _ _).trans_lt hStrict
    omega
  have hThetaThreshold : thetaLinearThreshold ≤ upper := by
    have hBase : thetaLinearThreshold + 1 < count :=
      (le_max_left _ _).trans_lt hStrict
    have hCountSub : thetaLinearThreshold ≤ count - 1 := by omega
    have hOneModulus : 1 ≤ modulus := hModulus
    exact hCountSub.trans (by
      simpa [upper, Nat.mul_comm] using Nat.le_mul_of_pos_left (count - 1) hModulus)
  have hTheta := theta_ge_half_mul upper hThetaThreshold
  have hCeil : ⌈2 + 4 * Chebyshev.theta modulus /
      (Real.log 2 * modulus)⌉₊ < count :=
    (le_max_right _ _).trans_lt hStrict
  have hThresholdReal : 2 + 4 * Chebyshev.theta modulus /
      (Real.log 2 * modulus) < count :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast hCeil)
  have hDenominator : 0 < Real.log 2 * (modulus : ℝ) :=
    mul_pos (Real.log_pos one_lt_two) (by positivity)
  have hExceptional : Chebyshev.theta modulus <
      (Real.log 2 * modulus) * (count - 2) / 4 := by
    have hRatio : 4 * Chebyshev.theta modulus / (Real.log 2 * modulus) <
        (count : ℝ) - 2 := by linarith
    have hMultiply := (div_lt_iff₀ hDenominator).mp hRatio
    nlinarith
  have hTotal := theta_sub_le_totalReducedPrimeLogSum hModulus (by omega : 1 ≤ count)
  have hUpperCast : (upper : ℝ) = (modulus : ℝ) * ((count : ℝ) - 1) := by
    dsimp only [upper]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ count)]
    norm_num
  rw [hUpperCast] at hTheta
  rw [show modulus * (count - 1) = upper by rfl, hUpperCast] at hTotal
  nlinarith [Real.log_pos one_lt_two]

theorem exists_dense_reduced_residue {modulus count : ℕ}
    (hModulus : 0 < modulus) (hThreshold : primeDensityThreshold modulus ≤ count) :
    ∃ residue : ℕ, residue < modulus ∧ modulus.Coprime residue ∧
      (Real.log 2 / 4) * ((modulus : ℝ) / Nat.totient modulus) * count ≤
        residuePrimeLogSum modulus count residue := by
  have hTotient : 0 < Nat.totient modulus := Nat.totient_pos.mpr hModulus
  have hNonempty : (reducedResidues modulus).Nonempty :=
    Finset.card_pos.mp (by simpa [card_reducedResidues] using hTotient)
  let target := (Real.log 2 / 4) * ((modulus : ℝ) / Nat.totient modulus) * count
  have hConstantSum :
      (∑ _residue ∈ reducedResidues modulus, target) =
        (Real.log 2 / 4) * modulus * count := by
    simp only [Finset.sum_const, nsmul_eq_mul, card_reducedResidues, target]
    have hTotientReal : (Nat.totient modulus : ℝ) ≠ 0 := by positivity
    field_simp
  have hSum : (∑ _residue ∈ reducedResidues modulus, target) ≤
      ∑ residue ∈ reducedResidues modulus, residuePrimeLogSum modulus count residue := by
    rw [hConstantSum]
    exact totalReducedPrimeLogSum_lower hModulus hThreshold
  obtain ⟨residue, hResidue, hLower⟩ :=
    Finset.exists_le_of_sum_le hNonempty hSum
  exact ⟨residue, (mem_reducedResidues.mp hResidue).1,
    (mem_reducedResidues.mp hResidue).2, hLower⟩

end Submission.WTrick
