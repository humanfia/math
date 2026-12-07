import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.NumberTheory.Chebyshev

open Set

open scoped BigOperators Nat.Prime

namespace Submission.PrimeReciprocal

noncomputable section

def intervalSum (T X : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc T X).filter Nat.Prime, 1 / (p : ℝ)

def strictIntervalSum (T X : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc T X).filter Nat.Prime, 1 / (p : ℝ)

private lemma sum_primeIndicator_Icc (X : ℕ) :
    ∑ k ∈ Finset.Icc 0 X, (if k.Prime then (1 : ℝ) else 0) = Nat.primeCounting X := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_zero]
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hkPrime : k.Prime <;> simp [hkPrime]

lemma intervalSum_eq_endpoint_add_strict (T X : ℕ) :
    intervalSum T X = (if T.Prime ∧ T ≤ X then 1 / (T : ℝ) else 0) +
      strictIntervalSum T X := by
  classical
  rw [intervalSum, strictIntervalSum]
  by_cases hTX : T ≤ X
  · rw [Finset.Icc_eq_cons_Ioc hTX, Finset.filter_cons]
    by_cases hTPrime : T.Prime
    · rw [if_pos hTPrime, if_pos ⟨hTPrime, hTX⟩]
      rw [Finset.sum_cons (by simp)]
    · rw [if_neg hTPrime, if_neg (by simp [hTPrime])]
      simp
  · have hXT : X < T := Nat.lt_of_not_ge hTX
    simp [Finset.Icc_eq_empty_of_lt hXT, Finset.Ioc_eq_empty_of_le hXT.le, hTX]

lemma strictIntervalSum_eq_abel {T X : ℕ} (hTX : T ≤ X) (hT : 1 < T) :
    strictIntervalSum T X =
      (Nat.primeCounting X : ℝ) / X - (Nat.primeCounting T : ℝ) / T +
        ∫ t in Set.Ioc (T : ℝ) X,
          (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2 := by
  classical
  let c : ℕ → ℝ := fun k => if k.Prime then 1 else 0
  have hdiff : ∀ t ∈ Set.Icc (T : ℝ) X,
      DifferentiableAt ℝ (fun x : ℝ => x⁻¹) t := by
    intro t ht
    exact (hasDerivAt_inv
      (ne_of_gt ((show (0 : ℝ) < T by positivity).trans_le ht.1))).differentiableAt
  have hint : MeasureTheory.IntegrableOn (deriv (fun x : ℝ => x⁻¹))
      (Set.Icc (T : ℝ) X) := by
    have hcontinuous : ContinuousOn (fun x : ℝ => -(x ^ 2)⁻¹) (Set.Icc (T : ℝ) X) := by
      exact ((continuousOn_id.pow 2).inv₀ fun x (hx : x ∈ Set.Icc (T : ℝ) X) => pow_ne_zero 2
        (ne_of_gt ((show (0 : ℝ) < T by positivity).trans_le hx.1))).neg
    simpa only [deriv_inv'] using hcontinuous.integrableOn_Icc
  have hab := sum_mul_eq_sub_sub_integral_mul' c hTX hdiff hint
  rw [show strictIntervalSum T X =
      ∑ k ∈ Finset.Ioc T X, (k : ℝ)⁻¹ * c k by
        simp [strictIntervalSum, c, Finset.sum_filter, one_div]]
  rw [hab, sum_primeIndicator_Icc, sum_primeIndicator_Icc]
  have hIntegral :
      (∫ t in Set.Ioc (T : ℝ) X,
        deriv (fun x : ℝ => x⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =
          -(∫ t in Set.Ioc (T : ℝ) X,
            (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2) := by
    rw [← MeasureTheory.integral_neg]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    rw [show ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
        (Nat.primeCounting ⌊t⌋₊ : ℝ) by exact sum_primeIndicator_Icc _]
    simp only [deriv_inv']
    ring
  rw [hIntegral]
  simp only [div_eq_mul_inv]
  ring

lemma intervalSum_le_abel {T X : ℕ} (hTX : T ≤ X) (hT : 1 < T) :
    intervalSum T X ≤ 1 / (T : ℝ) + (Nat.primeCounting X : ℝ) / X +
      ∫ t in Set.Ioc (T : ℝ) X, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2 := by
  rw [intervalSum_eq_endpoint_add_strict, strictIntervalSum_eq_abel hTX hT]
  have hTPos : (0 : ℝ) < T := by positivity
  have hEndpoint : (if T.Prime ∧ T ≤ X then 1 / (T : ℝ) else 0) ≤ 1 / (T : ℝ) := by
    split_ifs
    · exact le_rfl
    · exact (one_div_pos.mpr hTPos).le
  have hPiT : 0 ≤ (Nat.primeCounting T : ℝ) / T := by positivity
  linarith

lemma primeCounting_div_le (X : ℕ) (hX : 1 < X) :
    (Nat.primeCounting X : ℝ) / X ≤
      2 * Real.log 4 / Real.log X + 1 / √(X : ℝ) := by
  have hXReal : (1 : ℝ) < X := by exact_mod_cast hX
  have hXPos : (0 : ℝ) < X := zero_lt_one.trans hXReal
  have hChebyshev := Chebyshev.pi_le_log4_mul_div (x := (X : ℝ)) hXReal
  simp only [Nat.floor_natCast] at hChebyshev
  calc
    (Nat.primeCounting X : ℝ) / X ≤
        (Real.log 4 * (X : ℝ) / Real.log √(X : ℝ) + √(X : ℝ)) / X :=
      div_le_div_of_nonneg_right hChebyshev hXPos.le
    _ = 2 * Real.log 4 / Real.log X + 1 / √(X : ℝ) := by
      rw [Real.log_sqrt hXPos.le]
      have hlogPos : 0 < Real.log (X : ℝ) := Real.log_pos hXReal
      have hsqrtPos : 0 < √(X : ℝ) := Real.sqrt_pos.2 hXPos
      have hsqrtSq : √(X : ℝ) ^ 2 = X := Real.sq_sqrt hXPos.le
      rw [add_div]
      congr 1
      · field_simp
      · field_simp
        exact hsqrtSq

lemma primeCounting_div_sq_le {T : ℕ} {t : ℝ} (hT : 1 < T) (ht : (T : ℝ) ≤ t) :
    (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2 ≤
      2 * Real.log 4 * (t⁻¹ / Real.log t) + t ^ (-3 / 2 : ℝ) := by
  have hTReal : (1 : ℝ) < T := by exact_mod_cast hT
  have htOne : (1 : ℝ) < t := hTReal.trans_le ht
  have htPos : 0 < t := zero_lt_one.trans htOne
  have hChebyshev := Chebyshev.pi_le_log4_mul_div (x := t) htOne
  have htSqPos : 0 < t ^ 2 := sq_pos_of_pos htPos
  calc
    (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2 ≤
        (Real.log 4 * t / Real.log √t + √t) / t ^ 2 :=
      div_le_div_of_nonneg_right hChebyshev htSqPos.le
    _ = 2 * Real.log 4 * (t⁻¹ / Real.log t) + t ^ (-3 / 2 : ℝ) := by
      have hlogPos : 0 < Real.log t := Real.log_pos htOne
      have hrpow : t ^ (-3 / 2 : ℝ) = √t / t ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub htPos]
        norm_num
      rw [Real.log_sqrt htPos.le, hrpow]
      field_simp

lemma integral_inv_div_log {T X : ℝ} (hT : 1 < T) (hTX : T ≤ X) :
    ∫ t in T..X, t⁻¹ / Real.log t =
      Real.log (Real.log X) - Real.log (Real.log T) := by
  have hTPos : 0 < T := zero_lt_one.trans hT
  have hcontinuous : ContinuousOn (fun t : ℝ => Real.log (Real.log t)) (Set.Icc T X) := by
    intro t ht
    have htOne : 1 < t := hT.trans_le ht.1
    exact (Real.differentiableAt_log_log (ne_of_gt (zero_lt_one.trans htOne))
      (ne_of_gt htOne) (ne_of_gt (neg_one_lt_zero.trans (zero_lt_one.trans htOne)))).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo T X,
      HasDerivAt (fun t : ℝ => Real.log (Real.log t)) (t⁻¹ / Real.log t) t := by
    intro t ht
    have htOne : 1 < t := hT.trans ht.1
    exact Real.hasDerivAt_log_log (ne_of_gt (zero_lt_one.trans htOne))
      (ne_of_gt htOne) (ne_of_gt (neg_one_lt_zero.trans (zero_lt_one.trans htOne)))
  have hintegrable : IntervalIntegrable (fun t : ℝ => t⁻¹ / Real.log t)
      MeasureTheory.volume T X := by
    apply ContinuousOn.intervalIntegrable_of_Icc hTX
    exact (continuousOn_id.inv₀ fun t (ht : t ∈ Set.Icc T X) =>
      ne_of_gt (hTPos.trans_le ht.1)).div
        (continuousOn_id.log fun t ht => ne_of_gt (hTPos.trans_le ht.1))
        (fun t ht => ne_of_gt (Real.log_pos (hT.trans_le ht.1)))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTX hcontinuous hderiv hintegrable

lemma integral_rpow_neg_three_halves_le {T X : ℝ} (hT : 0 < T) (hTX : T ≤ X) :
    ∫ t in T..X, t ^ (-3 / 2 : ℝ) ≤ 2 / √T := by
  rw [intervalIntegral.integral_of_le hTX]
  have hintegrable := integrableOn_Ioi_rpow_of_lt
    (a := (-3 / 2 : ℝ)) (c := T) (by norm_num) hT
  have hnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi T)]
      (fun t : ℝ => t ^ (-3 / 2 : ℝ)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hT.trans ht).le _
  calc
    (∫ t in Set.Ioc T X, t ^ (-3 / 2 : ℝ)) ≤
        ∫ t in Set.Ioi T, t ^ (-3 / 2 : ℝ) :=
      MeasureTheory.setIntegral_mono_set hintegrable hnonneg (MeasureTheory.ae_of_all _ Set.Ioc_subset_Ioi_self)
    _ = -T ^ ((-3 / 2 : ℝ) + 1) / ((-3 / 2 : ℝ) + 1) :=
      integral_Ioi_rpow_of_lt (by norm_num) hT
    _ = 2 / √T := by
      rw [show (-3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num,
        Real.rpow_neg hT.le, ← Real.sqrt_eq_rpow]
      field_simp

lemma primeCounting_integral_le {T X : ℕ} (hT : 1 < T) (hTX : T ≤ X) :
    (∫ t in Set.Ioc (T : ℝ) X, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2) ≤
      2 * Real.log 4 *
          (Real.log (Real.log X) - Real.log (Real.log T)) +
        2 / √(T : ℝ) := by
  classical
  let c : ℕ → ℝ := fun k => if k.Prime then 1 else 0
  have hTPos : (0 : ℝ) < T := by positivity
  have hTXReal : (T : ℝ) ≤ X := by exact_mod_cast hTX
  have hbaseIntegrable : MeasureTheory.IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹)
      (Set.Icc (T : ℝ) X) := by
    exact ((continuousOn_id.pow 2).inv₀ fun t (ht : t ∈ Set.Icc (T : ℝ) X) => pow_ne_zero 2
      (ne_of_gt (hTPos.trans_le ht.1))).integrableOn_Icc
  have hcountIntegrable : MeasureTheory.IntegrableOn
      (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2)
      (Set.Icc (T : ℝ) X) := by
    have hsum := integrableOn_mul_sum_Icc c (m := 0) hTPos.le hbaseIntegrable
    apply hsum.congr_fun _ measurableSet_Icc
    intro t ht
    change (t ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2
    rw [show ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      (Nat.primeCounting ⌊t⌋₊ : ℝ) by exact sum_primeIndicator_Icc _]
    ring
  have hcountInterval : IntervalIntegrable
      (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2)
      MeasureTheory.volume T X := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hTXReal]
    exact hcountIntegrable
  have hinvLogContinuous : ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t)
      (Set.Icc (T : ℝ) X) :=
    (continuousOn_id.inv₀ fun t (ht : t ∈ Set.Icc (T : ℝ) X) => ne_of_gt (hTPos.trans_le ht.1)).div
      (continuousOn_id.log fun t ht => ne_of_gt (hTPos.trans_le ht.1))
      (fun t ht => ne_of_gt (Real.log_pos ((by exact_mod_cast hT : (1 : ℝ) < T).trans_le ht.1)))
  have hrpowContinuous : ContinuousOn (fun t : ℝ => t ^ (-3 / 2 : ℝ))
      (Set.Icc (T : ℝ) X) :=
    continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt (hTPos.trans_le ht.1))
  have hlogInterval : IntervalIntegrable
      (fun t : ℝ => 2 * Real.log 4 * (t⁻¹ / Real.log t))
      MeasureTheory.volume T X :=
    (continuousOn_const.mul hinvLogContinuous).intervalIntegrable_of_Icc hTXReal
  have hrpowInterval : IntervalIntegrable (fun t : ℝ => t ^ (-3 / 2 : ℝ))
      MeasureTheory.volume T X :=
    hrpowContinuous.intervalIntegrable_of_Icc hTXReal
  have hmajorantInterval : IntervalIntegrable
      (fun t : ℝ => 2 * Real.log 4 * (t⁻¹ / Real.log t) + t ^ (-3 / 2 : ℝ))
      MeasureTheory.volume T X :=
    hlogInterval.add hrpowInterval
  have hmono :
      (∫ t in (T : ℝ)..X, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2) ≤
        ∫ t in (T : ℝ)..X,
          2 * Real.log 4 * (t⁻¹ / Real.log t) + t ^ (-3 / 2 : ℝ) := by
    exact intervalIntegral.integral_mono_on hTXReal hcountInterval hmajorantInterval
      fun t ht => primeCounting_div_sq_le hT ht.1
  rw [← intervalIntegral.integral_of_le hTXReal]
  calc
    (∫ t in (T : ℝ)..X, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2) ≤
        ∫ t in (T : ℝ)..X,
          2 * Real.log 4 * (t⁻¹ / Real.log t) + t ^ (-3 / 2 : ℝ) := hmono
    _ = 2 * Real.log 4 *
          (Real.log (Real.log X) - Real.log (Real.log T)) +
        ∫ t in (T : ℝ)..X, t ^ (-3 / 2 : ℝ) := by
      rw [intervalIntegral.integral_add hlogInterval hrpowInterval]
      rw [intervalIntegral.integral_const_mul,
        integral_inv_div_log (T := (T : ℝ)) (X := (X : ℝ)) (by exact_mod_cast hT) hTXReal]
    _ ≤ 2 * Real.log 4 *
          (Real.log (Real.log X) - Real.log (Real.log T)) +
        2 / √(T : ℝ) := by
      gcongr
      exact integral_rpow_neg_three_halves_le hTPos hTXReal

lemma intervalSum_le_explicit {T X : ℕ} (hT : 1 < T) (hTX : T ≤ X) :
    intervalSum T X ≤
      1 / (T : ℝ) +
      (2 * Real.log 4 / Real.log X + 1 / √(X : ℝ)) +
      (2 * Real.log 4 *
          (Real.log (Real.log X) - Real.log (Real.log T)) +
        2 / √(T : ℝ)) := by
  have hAbel := intervalSum_le_abel hTX hT
  have hEndpoint := primeCounting_div_le X (hT.trans_le hTX)
  have hIntegral := primeCounting_integral_le hT hTX
  linarith

lemma log_log_pow_sub (T : ℕ) (hT : 1 < T) :
    Real.log (Real.log ((T : ℝ) ^ 50)) - Real.log (Real.log T) = Real.log 50 := by
  have hTReal : (1 : ℝ) < T := by exact_mod_cast hT
  have hlogTPos : 0 < Real.log (T : ℝ) := Real.log_pos hTReal
  rw [Real.log_pow, Real.log_mul (by norm_num) hlogTPos.ne']
  ring_nf

lemma log_fifty_lt_four : Real.log 50 < 4 := by
  have hlog : Real.log (50 : ℝ) = Real.log 2 + 2 * Real.log 5 := by
    rw [show (50 : ℝ) = 2 * (5 * 5) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [hlog]
  nlinarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

lemma main_log_term_lt : 2 * Real.log 4 * Real.log 50 < 56 / 5 := by
  have hlogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogFiftyPos : 0 < Real.log 50 := Real.log_pos (by norm_num)
  have hcoefficient : 4 * Real.log 2 < 14 / 5 := by
    nlinarith [Real.log_two_lt_d9]
  rw [Real.log_four_eq]
  calc
    2 * (2 * Real.log 2) * Real.log 50 =
        (4 * Real.log 2) * Real.log 50 := by ring
    _ < (14 / 5 : ℝ) * Real.log 50 :=
      mul_lt_mul_of_pos_right hcoefficient hlogFiftyPos
    _ < (14 / 5 : ℝ) * 4 :=
      mul_lt_mul_of_pos_left log_fifty_lt_four (by norm_num)
    _ = 56 / 5 := by norm_num

lemma error_terms_le {T : ℕ} (hTlarge : 10 ^ 2000 < T) :
    1 / (T : ℝ) +
      (2 * Real.log 4 / Real.log ((T : ℝ) ^ 50) +
        1 / √((T : ℝ) ^ 50)) +
      2 / √(T : ℝ) ≤ 4 / 5 := by
  have hHundredPow : 100 < 10 ^ 2000 := by
    set_option exponentiation.threshold 3000 in
      norm_num
  have hHundredT : 100 ≤ T := by omega
  clear hTlarge hHundredPow
  have hTPos : (0 : ℝ) < T := by positivity
  have hTOne : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hHundredTReal : (100 : ℝ) ≤ T := by exact_mod_cast hHundredT
  have hTlePow : (T : ℝ) ≤ (T : ℝ) ^ 50 := le_self_pow₀ hTOne (by norm_num)
  have hHundredPowReal : (100 : ℝ) ≤ (T : ℝ) ^ 50 := hHundredTReal.trans hTlePow
  have hsqrtT : (10 : ℝ) ≤ √(T : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact hHundredT
  have hsqrtPow : (10 : ℝ) ≤ √((T : ℝ) ^ 50) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact hHundredPowReal
  have hinvT : 1 / (T : ℝ) ≤ 1 / 100 := by
    exact one_div_le_one_div_of_le (by norm_num) hHundredTReal
  have hinvSqrtPow : 1 / √((T : ℝ) ^ 50) ≤ 1 / 10 := by
    exact one_div_le_one_div_of_le (by norm_num) hsqrtPow
  have htwoInvSqrtT : 2 / √(T : ℝ) ≤ 1 / 5 := by
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hsqrtT)).2
    nlinarith
  have hTwoT : (2 : ℝ) ≤ T := by nlinarith
  have hlogT : Real.log 2 ≤ Real.log (T : ℝ) := Real.log_le_log (by norm_num) hTwoT
  have hhalfLogT : (1 / 2 : ℝ) < Real.log (T : ℝ) := by
    have : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    exact this.trans_le hlogT
  have hlogPow : (10 : ℝ) ≤ Real.log ((T : ℝ) ^ 50) := by
    rw [Real.log_pow]
    norm_num at ⊢
    nlinarith
  have hlogPowPos : 0 < Real.log ((T : ℝ) ^ 50) := lt_of_lt_of_le (by norm_num) hlogPow
  have hlogFour : Real.log 4 ≤ 2 := by
    rw [Real.log_four_eq]
    nlinarith [Real.log_two_lt_d9]
  have hlogQuotient :
      2 * Real.log 4 / Real.log ((T : ℝ) ^ 50) ≤ 2 / 5 := by
    apply (div_le_iff₀ hlogPowPos).2
    nlinarith
  linarith

theorem intervalSum_pow_fifty_le (T : ℕ) (hTlarge : 10 ^ 2000 < T) :
    intervalSum T (T ^ 50) ≤ 12 := by
  have hT : 1 < T := by
    have : 1 < 10 ^ 2000 := one_lt_pow₀ (by norm_num) (by norm_num)
    omega
  have hTlePow : T ≤ T ^ 50 := le_self_pow (by omega) (by norm_num)
  have hexplicit := intervalSum_le_explicit hT hTlePow
  simp only [Nat.cast_pow] at hexplicit
  rw [log_log_pow_sub T hT] at hexplicit
  have herror := error_terms_le hTlarge
  have hmain := main_log_term_lt
  linarith

theorem primesLE_pow_fifty_sum_le (T : ℕ) (hTlarge : 10 ^ 2000 < T) :
    ∑ p ∈ Nat.primesLE (T ^ 50), (if T ≤ p then 1 / (p : ℝ) else 0) ≤ 12 := by
  rw [← Finset.sum_filter]
  have hfinset : (Nat.primesLE (T ^ 50)).filter (fun p => T ≤ p) =
      (Finset.Icc T (T ^ 50)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Icc]
    tauto
  rw [hfinset]
  exact intervalSum_pow_fifty_le T hTlarge

end

end Submission.PrimeReciprocal
