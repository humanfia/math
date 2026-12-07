import Submission.ChenTheorem.DyadicInterval.ChenWeight
import Submission.ChenTheorem.Lemma9.BombieriVinogradov.FinalEstimate
import Submission.ChenTheorem.Lemma9.BombieriVinogradov.Imprimitive
import Submission.ChenTheorem.Lemma9.LinearSieve.PowerSieveLevel

set_option maxRecDepth 4000

set_option autoImplicit false

open Filter Real Finset
open scoped Classical

namespace Chen.DyadicInterval

/-!
# Bombieri--Vinogradov remainders at both dyadic endpoints

The interval sieve is built directly with total mass `x / 2`.  Its remainder
is the difference of the two endpoint progression errors plus the harmless
rounding discrepancy between the exact interval length and `x / 2`.
-/

/-- The prefix immediately before the inclusive dyadic interval. -/
def lowerPrefixEndpoint (x : ℕ) : ℕ := lowerEndpoint x - 1

theorem lowerPrefixEndpoint_lt_lowerEndpoint {x : ℕ} (hx : 1 ≤ x) :
    lowerPrefixEndpoint x < lowerEndpoint x := by
  unfold lowerPrefixEndpoint
  exact Nat.sub_lt (lowerEndpoint_pos hx) (by omega)

theorem upperEndpoint_le_self (x : ℕ) : upperEndpoint x ≤ x := by
  unfold upperEndpoint
  omega

theorem lowerPrefixEndpoint_le_self (x : ℕ) : lowerPrefixEndpoint x ≤ x := by
  unfold lowerPrefixEndpoint lowerEndpoint
  omega

theorem upperEndpoint_tendsto : Tendsto upperEndpoint atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  refine ⟨N + 2, ?_⟩
  intro x hx
  unfold upperEndpoint
  omega

theorem lowerPrefixEndpoint_tendsto : Tendsto lowerPrefixEndpoint atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  refine ⟨2 * N + 2, ?_⟩
  intro x hx
  unfold lowerPrefixEndpoint lowerEndpoint
  omega

/-- The exact progression sum on `[a,b]` is the difference of its prefixes. -/
theorem progressionTheta_interval_eq_sub {a b q r : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ p ∈ Icc a b,
        if p.Prime ∧ p ≡ r [MOD q] then Real.log p else 0) =
      BombieriVinogradov.progressionTheta b q r -
        BombieriVinogradov.progressionTheta (a - 1) q r := by
  unfold BombieriVinogradov.progressionTheta
  rw [← LinearSieve.Icc_one_sdiff_Icc_one_pred ha hab]
  exact Finset.sum_sdiff_eq_sub
    (LinearSieve.Icc_one_pred_subset_Icc_one ha hab)

/-- A shifted-prime sieve supported directly on the dyadic interval. -/
noncomputable def primeIntervalSieve (x : ℕ) : BoundingSieve :=
  { LinearSieve.primeShiftSieve 2 (upperEndpoint x) (smallPrimes x)
      (fun _ hq => mem_smallPrimes_prime hq)
      (fun _ hq => mem_smallPrimes_odd hq) with
    support := (Icc (lowerEndpoint x) (upperEndpoint x)).image (fun p => p + 2)
    totalMass := (x : ℝ) / 2 }

theorem sum_primeInterval_support (x : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ (Icc (lowerEndpoint x) (upperEndpoint x)).image (fun p => p + 2), f n) =
      ∑ p ∈ Icc (lowerEndpoint x) (upperEndpoint x), f (p + 2) := by
  apply sum_image
  intro p _ q _ hpq
  exact Nat.add_right_cancel hpq

theorem primeIntervalSieve_multSum {x d : ℕ} (hx : 5 ≤ x) (hd : 0 < d) :
    (primeIntervalSieve x).multSum d =
      BombieriVinogradov.progressionTheta (upperEndpoint x) d
          (LinearSieve.negativeResidue 2 d) -
        BombieriVinogradov.progressionTheta (lowerPrefixEndpoint x) d
          (LinearSieve.negativeResidue 2 d) := by
  change (∑ n ∈ (Icc (lowerEndpoint x) (upperEndpoint x)).image (fun p => p + 2),
    if d ∣ n then LinearSieve.primeDifferenceWeight n 2 else 0) = _
  rw [sum_primeInterval_support]
  unfold lowerPrefixEndpoint
  rw [← progressionTheta_interval_eq_sub (lowerEndpoint_pos (by omega))
    (lowerEndpoint_le_upperEndpoint hx)]
  apply sum_congr rfl
  intro p _
  simp only [LinearSieve.primeDifferenceWeight, Nat.add_sub_cancel,
    LinearSieve.dvd_add_iff_modEq_negativeResidue 2 p d hd]
  split_ifs <;> simp_all

theorem primeIntervalSieve_siftedSum (x : ℕ) :
    (primeIntervalSieve x).siftedSum =
      LinearSieve.primeShiftIntervalSiftedSum 2 (lowerEndpoint x)
        (upperEndpoint x) (smallPrimes x) := by
  change (∑ n ∈ (Icc (lowerEndpoint x) (upperEndpoint x)).image (fun p => p + 2),
      if (smallPrimeProduct x).Coprime n then
        LinearSieve.primeDifferenceWeight n 2 else 0) = _
  rw [sum_primeInterval_support]
  unfold LinearSieve.primeShiftIntervalSiftedSum smallPrimeProduct
  apply sum_congr rfl
  intro p _
  simp only [LinearSieve.primeDifferenceWeight, Nat.add_sub_cancel]
  split_ifs <;> simp_all

/-- Difference between the exact interval length and the chosen mass `x/2`. -/
noncomputable def intervalLengthError (x : ℕ) : ℝ :=
  (upperEndpoint x : ℝ) - (lowerPrefixEndpoint x : ℝ) - (x : ℝ) / 2

theorem abs_intervalLengthError_le_two {x : ℕ} (hx : 5 ≤ x) :
    |intervalLengthError x| ≤ 2 := by
  unfold intervalLengthError upperEndpoint lowerPrefixEndpoint lowerEndpoint
  have htwo : 2 ≤ x := by omega
  have hone : 1 ≤ (x + 1) / 2 := by omega
  rw [Nat.cast_sub htwo, Nat.cast_sub hone]
  have hloNat : x ≤ 2 * ((x + 1) / 2) := by omega
  have hhiNat : 2 * ((x + 1) / 2) ≤ x + 1 := by omega
  have hlo : (x : ℝ) ≤ 2 * ((x + 1) / 2 : ℕ) := by exact_mod_cast hloNat
  have hhi : 2 * (((x + 1) / 2 : ℕ) : ℝ) ≤ x + 1 := by exact_mod_cast hhiNat
  rw [abs_le]
  constructor <;> norm_num <;> linarith

theorem two_coprime_smallPrimeProduct (x : ℕ) :
    Nat.Coprime 2 (smallPrimeProduct x) := by
  unfold smallPrimeProduct
  rw [Nat.coprime_prod_right_iff]
  intro q hq
  exact (Nat.coprime_primes Nat.prime_two (mem_smallPrimes_prime hq)).mpr
    (by
      intro heq
      subst q
      have := mem_smallPrimes_odd hq
      omega)

/-- Pointwise majorant for the interval remainder at modulus `d`. -/
noncomputable def intervalRemainderMajorant (x d : ℕ) : ℝ :=
  BombieriVinogradov.reducedThetaError (upperEndpoint x) d
      (LinearSieve.negativeResidue 2 d) +
    BombieriVinogradov.reducedThetaError (lowerPrefixEndpoint x) d
      (LinearSieve.negativeResidue 2 d) +
    2 * (Nat.totient d : ℝ)⁻¹

theorem intervalRemainderMajorant_nonneg (x d : ℕ) :
    0 ≤ intervalRemainderMajorant x d := by
  unfold intervalRemainderMajorant
  exact add_nonneg
    (add_nonneg
      (BombieriVinogradov.reducedThetaError_nonneg _ _ _)
      (BombieriVinogradov.reducedThetaError_nonneg _ _ _))
    (mul_nonneg (by norm_num) (inv_nonneg.mpr (by positivity)))

theorem primeIntervalSieve_rem {x d : ℕ} (hx : 5 ≤ x) (hd : 0 < d) :
    (primeIntervalSieve x).rem d =
      BombieriVinogradov.progressionTheta (upperEndpoint x) d
          (LinearSieve.negativeResidue 2 d) -
        BombieriVinogradov.progressionTheta (lowerPrefixEndpoint x) d
          (LinearSieve.negativeResidue 2 d) -
        (Nat.totient d : ℝ)⁻¹ * ((x : ℝ) / 2) := by
  rw [BoundingSieve.rem, primeIntervalSieve_multSum hx hd]
  rfl

theorem abs_intervalProgressionRemainder_le {x d : ℕ} (hx : 5 ≤ x)
    (hd : 0 < d) (hcop2d : Nat.Coprime 2 d) :
    |BombieriVinogradov.progressionTheta (upperEndpoint x) d
          (LinearSieve.negativeResidue 2 d) -
        BombieriVinogradov.progressionTheta (lowerPrefixEndpoint x) d
          (LinearSieve.negativeResidue 2 d) -
        (Nat.totient d : ℝ)⁻¹ * ((x : ℝ) / 2)| ≤
      intervalRemainderMajorant x d := by
  have hres := LinearSieve.negativeResidue_coprime 2 d hd hcop2d
  have hφ : (0 : ℝ) ≤ (Nat.totient d : ℝ)⁻¹ := by positivity
  have hlen := abs_intervalLengthError_le_two hx
  unfold intervalRemainderMajorant BombieriVinogradov.reducedThetaError
  rw [ite_eq_left hres, ite_eq_left hres]
  have halgebra :
      BombieriVinogradov.progressionTheta (upperEndpoint x) d
            (LinearSieve.negativeResidue 2 d) -
          BombieriVinogradov.progressionTheta (lowerPrefixEndpoint x) d
            (LinearSieve.negativeResidue 2 d) -
          (Nat.totient d : ℝ)⁻¹ * ((x : ℝ) / 2) =
        (BombieriVinogradov.progressionTheta (upperEndpoint x) d
            (LinearSieve.negativeResidue 2 d) -
            (upperEndpoint x : ℝ) / Nat.totient d) -
        (BombieriVinogradov.progressionTheta (lowerPrefixEndpoint x) d
            (LinearSieve.negativeResidue 2 d) -
            (lowerPrefixEndpoint x : ℝ) / Nat.totient d) +
        (Nat.totient d : ℝ)⁻¹ * intervalLengthError x := by
    unfold intervalLengthError
    ring
  rw [halgebra]
  calc
    |_ + _ + _| ≤
        |BombieriVinogradov.progressionTheta (upperEndpoint x) d
            (LinearSieve.negativeResidue 2 d) -
            (upperEndpoint x : ℝ) / Nat.totient d| +
          |BombieriVinogradov.progressionTheta (lowerPrefixEndpoint x) d
            (LinearSieve.negativeResidue 2 d) -
            (lowerPrefixEndpoint x : ℝ) / Nat.totient d| +
          |(Nat.totient d : ℝ)⁻¹ * intervalLengthError x| := by
      exact (abs_add_le _ _).trans
        (_root_.add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hφ]
      have hlast := mul_le_mul_of_nonneg_left hlen hφ
      nlinarith

theorem abs_primeIntervalSieve_rem_le {x d : ℕ} (hx : 5 ≤ x)
    (hddiv : d ∣ smallPrimeProduct x) :
    |(primeIntervalSieve x).rem d| ≤ intervalRemainderMajorant x d := by
  have hprodpos : 0 < smallPrimeProduct x := by
    unfold smallPrimeProduct
    exact Finset.prod_pos fun q hq => (mem_smallPrimes_prime hq).pos
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hddiv hprodpos
  have hcop2d : Nat.Coprime 2 d :=
    (two_coprime_smallPrimeProduct x).of_dvd_right hddiv
  rw [primeIntervalSieve_rem hx hdpos]
  exact abs_intervalProgressionRemainder_le hx hdpos hcop2d

/-- The dyadic interval sequence restricted by `k ∣ n+2`. -/
noncomputable def primeIntervalSubsequenceSieve (x k : ℕ) : BoundingSieve :=
  { primeIntervalSieve x with
    weights := fun n => if k ∣ n then LinearSieve.primeDifferenceWeight n 2 else 0
    weights_nonneg := by
      intro n
      split_ifs
      · exact LinearSieve.primeDifferenceWeight_nonneg n 2
      · exact le_rfl
    totalMass := (x : ℝ) / (2 * Nat.totient k) }

theorem primeIntervalSubsequenceSieve_multSum {x k d : ℕ} (hx : 5 ≤ x)
    (hdk : d.Coprime k) (hdkpos : 0 < d * k) :
    (primeIntervalSubsequenceSieve x k).multSum d =
      BombieriVinogradov.progressionTheta (upperEndpoint x) (d * k)
          (LinearSieve.negativeResidue 2 (d * k)) -
        BombieriVinogradov.progressionTheta (lowerPrefixEndpoint x) (d * k)
          (LinearSieve.negativeResidue 2 (d * k)) := by
  rw [← primeIntervalSieve_multSum hx hdkpos]
  apply sum_congr rfl
  intro n _
  have hdiv : d * k ∣ n ↔ d ∣ n ∧ k ∣ n :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_right d k) h,
        dvd_trans (dvd_mul_left k d) h⟩,
      fun h => hdk.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  change (if d ∣ n then
      (if k ∣ n then LinearSieve.primeDifferenceWeight n 2 else 0) else 0) =
    if d * k ∣ n then LinearSieve.primeDifferenceWeight n 2 else 0
  simp only [hdiv]
  split_ifs <;> simp_all

theorem primeIntervalSubsequenceSieve_rem {x k d : ℕ} (hx : 5 ≤ x)
    (hdk : d.Coprime k) (hdkpos : 0 < d * k) :
    (primeIntervalSubsequenceSieve x k).rem d =
      BombieriVinogradov.progressionTheta (upperEndpoint x) (d * k)
          (LinearSieve.negativeResidue 2 (d * k)) -
        BombieriVinogradov.progressionTheta (lowerPrefixEndpoint x) (d * k)
          (LinearSieve.negativeResidue 2 (d * k)) -
        (Nat.totient (d * k) : ℝ)⁻¹ * ((x : ℝ) / 2) := by
  rw [BoundingSieve.rem,
    primeIntervalSubsequenceSieve_multSum hx hdk hdkpos]
  simp only [primeIntervalSubsequenceSieve, primeIntervalSieve,
    LinearSieve.primeShiftSieve, LinearSieve.primeDifferenceSieve,
    LinearSieve.primeDensity_apply, Nat.totient_mul hdk, Nat.cast_mul]
  have hdpos : 0 < d := Nat.pos_of_ne_zero fun hd => by
    subst d
    simp at hdkpos
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk => by
    subst k
    simp at hdkpos
  have hφd : (0 : ℝ) < Nat.totient d := by
    exact_mod_cast Nat.totient_pos.mpr hdpos
  have hφk : (0 : ℝ) < Nat.totient k := by
    exact_mod_cast Nat.totient_pos.mpr hkpos
  field_simp [hφd.ne', hφk.ne']

theorem primeIntervalSubsequenceSieve_siftedSum (x k : ℕ) :
    (primeIntervalSubsequenceSieve x k).siftedSum =
      LinearSieve.primeShiftIntervalSiftedSumAt 2 (lowerEndpoint x)
        (upperEndpoint x) k (smallPrimes x) := by
  change (∑ n ∈ (Icc (lowerEndpoint x) (upperEndpoint x)).image (fun p => p + 2),
      if (smallPrimeProduct x).Coprime n then
        (if k ∣ n then LinearSieve.primeDifferenceWeight n 2 else 0) else 0) = _
  rw [sum_primeInterval_support]
  unfold LinearSieve.primeShiftIntervalSiftedSumAt smallPrimeProduct
  apply sum_congr rfl
  intro p _
  simp only [LinearSieve.primeDifferenceWeight, Nat.add_sub_cancel]
  split_ifs <;> simp_all

/-- Finite Rosser bounds for one middle-prime subsequence, retaining the
actual divisor support so that `(q,d) ↦ q*d` can later be summed injectively. -/
theorem primeIntervalSubsequence_rosser_bounds {x k : ℕ} (hx : 5 ≤ x)
    (hk : 0 < k) (h2k : Nat.Coprime 2 k)
    (hkP : k.Coprime (smallPrimeProduct x))
    (D : ℝ) (hD : 1 < D) (Q : ℕ) (hDQ : D ≤ Q) :
    ((x : ℝ) / (2 * Nat.totient k)) *
          LinearSieve.rosserEval (smallPrimes x) LinearSieve.primeDensity
            (smallSieveCutoff x) false D -
        (∑ d ∈ (smallPrimeProduct x).divisors with d ≤ Q,
          intervalRemainderMajorant x (d * k)) ≤
      LinearSieve.primeShiftIntervalSiftedSumAt 2 (lowerEndpoint x)
        (upperEndpoint x) k (smallPrimes x) ∧
    LinearSieve.primeShiftIntervalSiftedSumAt 2 (lowerEndpoint x)
        (upperEndpoint x) k (smallPrimes x) ≤
      ((x : ℝ) / (2 * Nat.totient k)) *
          LinearSieve.rosserEval (smallPrimes x) LinearSieve.primeDensity
            (smallSieveCutoff x) true D +
        (∑ d ∈ (smallPrimeProduct x).divisors with d ≤ Q,
          intervalRemainderMajorant x (d * k)) := by
  have h := LinearSieve.rosser_sieve_bounds_of_divisor_remainders
    (primeIntervalSubsequenceSieve x k) (smallPrimes x)
    (fun _ hq => mem_smallPrimes_prime hq) rfl
    (smallSieveCutoff x) (fun _ hq => mem_smallPrimes_lt_cutoff hq)
    D hD Q hDQ (fun d => intervalRemainderMajorant x (d * k))
    (fun d hd _ => ?_)
  · rw [primeIntervalSubsequenceSieve_siftedSum] at h
    exact h
  · have hddiv := (Nat.mem_divisors.mp hd).1
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdk : d.Coprime k := (hkP.of_dvd_right hddiv).symm
    have hdkpos := Nat.mul_pos hdpos hk
    rw [primeIntervalSubsequenceSieve_rem hx hdk hdkpos]
    exact abs_intervalProgressionRemainder_le hx hdkpos
      ((two_coprime_smallPrimeProduct x).of_dvd_right hddiv |>.mul_right h2k)

private theorem sieveLevel_le_bv_of_comparable {x y : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hx : 2 ≤ x) (hy : 2 ≤ y) (hyx : y ≤ x)
    (hxy : x ≤ 4 * y) (hlog : 2 ≤ Real.log (x : ℝ))
    (hlevel : (sieveLevel x : ℝ) ≤
      Real.sqrt x / Real.log x ^ (B + 1)) :
    (sieveLevel x : ℝ) ≤ Real.sqrt y / Real.log y ^ B := by
  have hxpos : (0 : ℝ) < x := by positivity
  have hypos : (0 : ℝ) < y := by positivity
  have hlogxpos : 0 < Real.log (x : ℝ) := by linarith
  have hlogypos : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hlogyx : Real.log (y : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log hypos (by exact_mod_cast hyx)
  have hpows : Real.log (y : ℝ) ^ B ≤ Real.log (x : ℝ) ^ B :=
    Real.rpow_le_rpow hlogypos.le hlogyx hB
  have hsqrt : Real.sqrt (x : ℝ) ≤ 2 * Real.sqrt (y : ℝ) := by
    have hxcast : (x : ℝ) ≤ 4 * y := by exact_mod_cast hxy
    have hsx := Real.sq_sqrt hxpos.le
    have hsy := Real.sq_sqrt hypos.le
    have hsx0 := Real.sqrt_nonneg (x : ℝ)
    have hsy0 := Real.sqrt_nonneg (y : ℝ)
    nlinarith
  have hratio : Real.sqrt (x : ℝ) / Real.log x ≤ Real.sqrt y := by
    rw [div_le_iff₀ hlogxpos]
    nlinarith [Real.sqrt_nonneg (y : ℝ)]
  have hpowadd : Real.log (x : ℝ) ^ (B + 1) =
      Real.log x ^ B * Real.log x := by
    rw [Real.rpow_add hlogxpos, Real.rpow_one]
  calc
    (sieveLevel x : ℝ) ≤ Real.sqrt x / Real.log x ^ (B + 1) := hlevel
    _ = (Real.sqrt x / Real.log x) / Real.log x ^ B := by
      rw [hpowadd]
      field_simp
    _ ≤ Real.sqrt y / Real.log x ^ B :=
      div_le_div_of_nonneg_right hratio (Real.rpow_nonneg hlogxpos.le B)
    _ ≤ Real.sqrt y / Real.log y ^ B :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
        (Real.rpow_pos_of_pos hlogypos B) hpows

theorem eventually_sieveLevel_le_upperEndpoint_bv (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ x : ℕ in atTop,
      (sieveLevel x : ℝ) ≤
        Real.sqrt (upperEndpoint x) / Real.log (upperEndpoint x) ^ B := by
  have hlevel := LinearSieve.eventually_powerSieveCutoff_le_bv_level
    ((4999 : ℝ) / 10000) (by norm_num) (B + 1)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hlevel, hlog, eventually_ge_atTop 8] with x hlevel hlog hx
  apply sieveLevel_le_bv_of_comparable hB (by omega) (by
      unfold upperEndpoint
      omega) (upperEndpoint_le_self x) (by
      unfold upperEndpoint
      omega) hlog
  simpa only [sieveLevel] using hlevel

theorem eventually_sieveLevel_le_lowerPrefixEndpoint_bv (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ x : ℕ in atTop,
      (sieveLevel x : ℝ) ≤
        Real.sqrt (lowerPrefixEndpoint x) /
          Real.log (lowerPrefixEndpoint x) ^ B := by
  have hlevel := LinearSieve.eventually_powerSieveCutoff_le_bv_level
    ((4999 : ℝ) / 10000) (by norm_num) (B + 1)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hlevel, hlog, eventually_ge_atTop 8] with x hlevel hlog hx
  apply sieveLevel_le_bv_of_comparable hB (by omega) (by
      unfold lowerPrefixEndpoint lowerEndpoint
      omega) (lowerPrefixEndpoint_le_self x) (by
      unfold lowerPrefixEndpoint lowerEndpoint
      omega) hlog
  simpa only [sieveLevel] using hlevel

/-- The sum of the two endpoint progression-error families. -/
noncomputable def endpointThetaErrorSum (x : ℕ) : ℝ :=
  (∑ d ∈ Icc 1 (sieveLevel x),
      BombieriVinogradov.reducedThetaError (upperEndpoint x) d
        (LinearSieve.negativeResidue 2 d)) +
    ∑ d ∈ Icc 1 (sieveLevel x),
      BombieriVinogradov.reducedThetaError (lowerPrefixEndpoint x) d
        (LinearSieve.negativeResidue 2 d)

/-- The endpoint-length rounding contribution, kept with its totient weight. -/
noncomputable def endpointRoundingSum (x : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 (sieveLevel x), 2 * (Nat.totient d : ℝ)⁻¹

theorem sum_intervalRemainderMajorant_eq (x : ℕ) :
    (∑ d ∈ Icc 1 (sieveLevel x), intervalRemainderMajorant x d) =
      endpointThetaErrorSum x + endpointRoundingSum x := by
  unfold intervalRemainderMajorant endpointThetaErrorSum endpointRoundingSum
  rw [← sum_add_distrib, ← sum_add_distrib]

private theorem eventually_half_log_le_log_of_comparable
    (y : ℕ → ℕ) (hy : ∀ᶠ x : ℕ in atTop, 1 ≤ y x ∧ x ≤ 4 * y x) :
    ∀ᶠ x : ℕ in atTop,
      Real.log (x : ℝ) / 2 ≤ Real.log (y x : ℝ) := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2 * Real.log 4))
  filter_upwards [hy, hlog, eventually_ge_atTop 1] with x hxy hlog hx
  have hxpos : (0 : ℝ) < x := by positivity
  have hypos : (0 : ℝ) < y x := by exact_mod_cast hxy.1
  have hdiv : (x : ℝ) / 4 ≤ y x := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    exact_mod_cast (by simpa [mul_comm] using hxy.2)
  have hlogmono : Real.log ((x : ℝ) / 4) ≤ Real.log (y x : ℝ) :=
    Real.log_le_log (div_pos hxpos (by norm_num)) hdiv
  rw [Real.log_div hxpos.ne' (by norm_num : (4 : ℝ) ≠ 0)] at hlogmono
  change 2 * Real.log 4 ≤ Real.log (x : ℝ) at hlog
  linarith

theorem eventually_half_log_le_log_upperEndpoint :
    ∀ᶠ x : ℕ in atTop,
      Real.log (x : ℝ) / 2 ≤ Real.log (upperEndpoint x : ℝ) := by
  apply eventually_half_log_le_log_of_comparable upperEndpoint
  filter_upwards [eventually_ge_atTop 8] with x hx
  constructor
  · unfold upperEndpoint
    omega
  · unfold upperEndpoint
    omega

theorem eventually_half_log_le_log_lowerPrefixEndpoint :
    ∀ᶠ x : ℕ in atTop,
      Real.log (x : ℝ) / 2 ≤ Real.log (lowerPrefixEndpoint x : ℝ) := by
  apply eventually_half_log_le_log_of_comparable lowerPrefixEndpoint
  filter_upwards [eventually_ge_atTop 8] with x hx
  constructor
  · unfold lowerPrefixEndpoint lowerEndpoint
    omega
  · unfold lowerPrefixEndpoint lowerEndpoint
    omega

/-- Raising the logarithmic saving exponent strictly decreases the scale by a
little-o factor. -/
theorem div_log_rpow_isLittleO_div_log_rpow {A S : ℝ} (hAS : A < S) :
    (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ) ^ S) =o[atTop]
      (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ) ^ A) := by
  have hne : ∀ᶠ x : ℕ in atTop,
      (x : ℝ) / Real.log (x : ℝ) ^ A = 0 →
        (x : ℝ) / Real.log (x : ℝ) ^ S = 0 := by
    filter_upwards [eventually_gt_atTop 1] with x hx hzero
    have hxpos : (0 : ℝ) < x := by positivity
    have hlog : 0 < Real.log (x : ℝ) :=
      Real.log_pos (by exact_mod_cast hx)
    exact (div_ne_zero hxpos.ne'
      (Real.rpow_pos_of_pos hlog A).ne') hzero |>.elim
  rw [Asymptotics.isLittleO_iff_tendsto' hne]
  have hquot :
      (fun x : ℕ =>
        ((x : ℝ) / Real.log (x : ℝ) ^ S) /
          ((x : ℝ) / Real.log (x : ℝ) ^ A)) =ᶠ[atTop]
        (fun x : ℕ => Real.log (x : ℝ) ^ (-(S - A))) := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hxpos : (0 : ℝ) < x := by positivity
    have hlog : 0 < Real.log (x : ℝ) :=
      Real.log_pos (by exact_mod_cast hx)
    calc
      ((x : ℝ) / Real.log (x : ℝ) ^ S) /
          ((x : ℝ) / Real.log (x : ℝ) ^ A) =
          Real.log (x : ℝ) ^ A / Real.log (x : ℝ) ^ S := by
        field_simp [hxpos.ne', (Real.rpow_pos_of_pos hlog A).ne',
          (Real.rpow_pos_of_pos hlog S).ne']
      _ = Real.log (x : ℝ) ^ (A - S) :=
        (Real.rpow_sub hlog A S).symm
      _ = Real.log (x : ℝ) ^ (-(S - A)) := by ring_nf
  exact Tendsto.congr' hquot.symm
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hAS)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

private theorem endpoint_bv_bound_to_global {x y : ℕ} {C S : ℝ}
    (hC : 0 ≤ C) (hS : 0 ≤ S) (hyx : y ≤ x)
    (hxlog : 0 < Real.log (x : ℝ)) (hylog : 0 < Real.log (y : ℝ))
    (hhalf : Real.log (x : ℝ) / 2 ≤ Real.log (y : ℝ)) :
    C * (y : ℝ) / Real.log (y : ℝ) ^ S ≤
      (C * (2 : ℝ) ^ S) * (x : ℝ) / Real.log (x : ℝ) ^ S := by
  have hpow : (Real.log (x : ℝ) / 2) ^ S ≤ Real.log (y : ℝ) ^ S :=
    Real.rpow_le_rpow (div_nonneg hxlog.le (by norm_num)) hhalf hS
  have hnum : C * (y : ℝ) ≤ C * x := by
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hyx) hC
  calc
    C * (y : ℝ) / Real.log (y : ℝ) ^ S ≤
        C * (x : ℝ) / Real.log (y : ℝ) ^ S :=
      div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hylog.le S)
    _ ≤ C * (x : ℝ) / (Real.log (x : ℝ) / 2) ^ S :=
      div_le_div_of_nonneg_left (mul_nonneg hC (by positivity))
        (Real.rpow_pos_of_pos (div_pos hxlog (by norm_num)) S) hpow
    _ = (C * (2 : ℝ) ^ S) * (x : ℝ) / Real.log (x : ℝ) ^ S := by
      rw [Real.div_rpow hxlog.le (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [Real.rpow_pos_of_pos hxlog S,
        Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) S]

theorem endpointThetaErrorSum_nonneg (x : ℕ) : 0 ≤ endpointThetaErrorSum x := by
  unfold endpointThetaErrorSum
  exact add_nonneg
    (sum_nonneg fun d _ => BombieriVinogradov.reducedThetaError_nonneg _ d _)
    (sum_nonneg fun d _ => BombieriVinogradov.reducedThetaError_nonneg _ d _)

/-- Simultaneous two-endpoint Bombieri--Vinogradov control, with arbitrary
logarithmic saving. -/
theorem endpointThetaErrorSum_isLittleO (A : ℝ) (hA : 0 ≤ A) :
    endpointThetaErrorSum =o[atTop]
      (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ) ^ A) := by
  let S : ℝ := A + 2
  have hS : 0 < S := by dsimp only [S]; linarith
  obtain ⟨B, C, hB, hC, herr⟩ :=
    BombieriVinogradov.thetaStatement_reduced_errors
      (BombieriVinogradov.thetaStatement_of_statement
        BombieriVinogradov.bombieriVinogradov) S hS
  have herrUpper := upperEndpoint_tendsto.eventually herr
  have herrLower := lowerPrefixEndpoint_tendsto.eventually herr
  have hbig : endpointThetaErrorSum =O[atTop]
      (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ) ^ S) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * (C * (2 : ℝ) ^ S), ?_⟩
    filter_upwards [herrUpper, herrLower,
      eventually_sieveLevel_le_upperEndpoint_bv B hB.le,
      eventually_sieveLevel_le_lowerPrefixEndpoint_bv B hB.le,
      eventually_half_log_le_log_upperEndpoint,
      eventually_half_log_le_log_lowerPrefixEndpoint,
      eventually_gt_atTop 8] with x hu hl hQu hQl hhalfU hhalfL hx
    have hxlog : 0 < Real.log (x : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have hUpos : 0 < Real.log (upperEndpoint x : ℝ) :=
      Real.log_pos (by
        exact_mod_cast (show 1 < upperEndpoint x by
          unfold upperEndpoint
          omega))
    have hLpos : 0 < Real.log (lowerPrefixEndpoint x : ℝ) :=
      Real.log_pos (by
        exact_mod_cast (show 1 < lowerPrefixEndpoint x by
          unfold lowerPrefixEndpoint lowerEndpoint
          omega))
    have hu0 := hu (sieveLevel x) hQu
      (fun d => LinearSieve.negativeResidue 2 d)
    have hl0 := hl (sieveLevel x) hQl
      (fun d => LinearSieve.negativeResidue 2 d)
    have hu1 := hu0.trans (endpoint_bv_bound_to_global hC.le hS.le
      (upperEndpoint_le_self x) hxlog hUpos hhalfU)
    have hl1 := hl0.trans (endpoint_bv_bound_to_global hC.le hS.le
      (lowerPrefixEndpoint_le_self x) hxlog hLpos hhalfL)
    have hscale : 0 ≤ (x : ℝ) / Real.log (x : ℝ) ^ S := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (endpointThetaErrorSum_nonneg x), abs_of_nonneg hscale]
    unfold endpointThetaErrorSum
    calc
      _ ≤ (C * (2 : ℝ) ^ S) * (x : ℝ) / Real.log (x : ℝ) ^ S +
          (C * (2 : ℝ) ^ S) * (x : ℝ) / Real.log (x : ℝ) ^ S :=
        add_le_add hu1 hl1
      _ = 2 * (C * (2 : ℝ) ^ S) *
          ((x : ℝ) / Real.log (x : ℝ) ^ S) := by ring
  exact hbig.trans_isLittleO
    (div_log_rpow_isLittleO_div_log_rpow (by dsimp only [S]; linarith))

theorem endpointRoundingSum_nonneg (x : ℕ) : 0 ≤ endpointRoundingSum x := by
  unfold endpointRoundingSum
  exact sum_nonneg fun _ _ => mul_nonneg (by norm_num) (inv_nonneg.mpr (by positivity))

theorem endpointRoundingSum_le_level (x : ℕ) :
    endpointRoundingSum x ≤ 2 * (sieveLevel x : ℝ) := by
  unfold endpointRoundingSum
  calc
    (∑ d ∈ Icc 1 (sieveLevel x), 2 * (Nat.totient d : ℝ)⁻¹) ≤
        ∑ _d ∈ Icc 1 (sieveLevel x), (2 : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hdpos : 0 < d := (mem_Icc.mp hd).1
      have hφ : (1 : ℝ) ≤ Nat.totient d := by
        exact_mod_cast Nat.totient_pos.mpr hdpos
      nlinarith [inv_le_one_of_one_le₀ hφ]
    _ = 2 * (sieveLevel x : ℝ) := by simp [mul_comm]

theorem endpointRoundingSum_isLittleO (A : ℝ) (_hA : 0 ≤ A) :
    endpointRoundingSum =o[atTop]
      (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ) ^ A) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let α : ℝ := (4999 : ℝ) / 10000
  have hgap : 0 < 1 - α := by dsimp only [α]; norm_num
  have hsmallReal :=
    (isLittleO_log_rpow_rpow_atTop A hgap).def (show 0 < c / 2 by positivity)
  have hsmall := tendsto_natCast_atTop_atTop.eventually hsmallReal
  filter_upwards [hsmall, eventually_gt_atTop 1] with x hsmall hx
  have hxpos : (0 : ℝ) < x := by positivity
  have hlogpos : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast hx)
  have hlogpow : 0 < Real.log (x : ℝ) ^ A :=
    Real.rpow_pos_of_pos hlogpos A
  have hsmall' : Real.log (x : ℝ) ^ A ≤
      (c / 2) * (x : ℝ) ^ (1 - α) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlogpos.le A),
      Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le (1 - α))] using hsmall
  have hlevel : (sieveLevel x : ℝ) ≤ (x : ℝ) ^ α := by
    unfold sieveLevel LinearSieve.powerSieveCutoff α
    exact Nat.floor_le (Real.rpow_nonneg hxpos.le α)
  have hround := endpointRoundingSum_le_level x
  have htarget : 0 ≤ (x : ℝ) / Real.log (x : ℝ) ^ A := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (endpointRoundingSum_nonneg x), abs_of_nonneg htarget]
  apply hround.trans
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hlogpow).2
  calc
    2 * (sieveLevel x : ℝ) * Real.log (x : ℝ) ^ A ≤
        2 * (x : ℝ) ^ α * ((c / 2) * (x : ℝ) ^ (1 - α)) := by
      gcongr
    _ = c * (x : ℝ) := by
      rw [show 2 * (x : ℝ) ^ α * ((c / 2) * (x : ℝ) ^ (1 - α)) =
        c * ((x : ℝ) ^ α * (x : ℝ) ^ (1 - α)) by ring,
        ← Real.rpow_add hxpos]
      norm_num

/-- Formula (5): the complete interval remainder family has arbitrary
logarithmic saving at the common level `D = floor(x^(4999/10000))`. -/
theorem intervalRemainderSum_isLittleO (A : ℝ) (hA : 0 ≤ A) :
    (fun x : ℕ =>
      ∑ d ∈ Icc 1 (sieveLevel x), intervalRemainderMajorant x d) =o[atTop]
      (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ) ^ A) := by
  have h := (endpointThetaErrorSum_isLittleO A hA).add
    (endpointRoundingSum_isLittleO A hA)
  exact h.congr'
    (Eventually.of_forall fun x => (sum_intervalRemainderMajorant_eq x).symm)
    Filter.EventuallyEq.rfl

/-- Direct finite lower/upper Rosser bounds with the correct interval mass. -/
theorem primeInterval_rosser_bounds {x : ℕ} (hx : 5 ≤ x)
    (D : ℝ) (hD : 1 < D) (Q : ℕ) (hDQ : D ≤ Q) :
    ((x : ℝ) / 2) *
          LinearSieve.rosserEval (smallPrimes x) LinearSieve.primeDensity
            (smallSieveCutoff x) false D -
        (∑ d ∈ Icc 1 Q, intervalRemainderMajorant x d) ≤
      LinearSieve.primeShiftIntervalSiftedSum 2 (lowerEndpoint x)
        (upperEndpoint x) (smallPrimes x) ∧
    LinearSieve.primeShiftIntervalSiftedSum 2 (lowerEndpoint x)
        (upperEndpoint x) (smallPrimes x) ≤
      ((x : ℝ) / 2) *
          LinearSieve.rosserEval (smallPrimes x) LinearSieve.primeDensity
            (smallSieveCutoff x) true D +
        (∑ d ∈ Icc 1 Q, intervalRemainderMajorant x d) := by
  have h := LinearSieve.rosser_sieve_bounds_of_remainders
    (primeIntervalSieve x) (smallPrimes x)
    (fun _ hq => mem_smallPrimes_prime hq) rfl
    (smallSieveCutoff x) (fun _ hq => mem_smallPrimes_lt_cutoff hq)
    D hD Q hDQ (intervalRemainderMajorant x)
    (intervalRemainderMajorant_nonneg x) (fun d hd _ => ?_)
  · rw [primeIntervalSieve_siftedSum] at h
    exact h
  · exact abs_primeIntervalSieve_rem_le hx (Nat.mem_divisors.mp hd).1

end Chen.DyadicInterval
