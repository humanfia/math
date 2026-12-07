import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.SelbergSieve
import Submission.PrimeReciprocal

open Finset

open scoped ArithmeticFunction.Moebius BigOperators

namespace Submission.Sieve

noncomputable section

def reciprocalNat : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else (n : ℝ)⁻¹
  map_zero' := rfl

@[simp]
lemma reciprocalNat_zero : reciprocalNat 0 = 0 := rfl

@[simp]
lemma reciprocalNat_one : reciprocalNat 1 = 1 := by
  simp [reciprocalNat]

@[simp]
lemma reciprocalNat_of_pos {n : ℕ} (hn : 0 < n) : reciprocalNat n = (n : ℝ)⁻¹ := by
  simp [reciprocalNat, hn.ne']

lemma reciprocalNat_isMultiplicative : reciprocalNat.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [reciprocalNat]
  intro m n hm hn hmn
  simp only [reciprocalNat, ArithmeticFunction.coe_mk, hm, hn, mul_eq_zero, ↓reduceIte]
  rw [Nat.cast_mul, mul_inv_rev]
  exact mul_comm _ _

def intervalSieve (P k N : ℕ) (hP : Squarefree P) : BoundingSieve where
  support := Ico k (k + N)
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fun _ => 1
  weights_nonneg := fun _ => by positivity
  totalMass := N
  nu := reciprocalNat
  nu_mult := reciprocalNat_isMultiplicative
  nu_pos_of_prime := by
    intro p hp hpdvd
    rw [reciprocalNat_of_pos hp.pos]
    exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hpdvd
    rw [reciprocalNat_of_pos hp.pos]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

def reciprocalSelbergTerm : ArithmeticFunction ℝ :=
  reciprocalNat.pmul (.prodPrimeFactors fun p => (1 - reciprocalNat p)⁻¹)

@[simp]
lemma reciprocalSelbergTerm_one : reciprocalSelbergTerm 1 = 1 := by
  rw [reciprocalSelbergTerm, ArithmeticFunction.pmul_apply]
  simp [reciprocalNat, ArithmeticFunction.prodPrimeFactors_apply]

lemma intervalSieve_selbergTerms (P k N : ℕ) (hP : Squarefree P) :
    (intervalSieve P k N hP).selbergTerms = reciprocalSelbergTerm := rfl

def levelDivisors (P z : ℕ) : Finset ℕ :=
  P.divisors.filter fun d => d < z

def coprimeLevelDivisors (P z d : ℕ) : Finset ℕ :=
  (levelDivisors P z).filter fun m => d.Coprime m ∧ d * m < z

def selbergG (P z : ℕ) : ℝ :=
  ∑ d ∈ levelDivisors P z, reciprocalSelbergTerm d

def fullSelbergG (P : ℕ) : ℝ :=
  ∑ d ∈ P.divisors, reciprocalSelbergTerm d

def restrictedSelbergG (P z d : ℕ) : ℝ :=
  ∑ m ∈ coprimeLevelDivisors P z d, reciprocalSelbergTerm m

def optimalWeight (P z : ℕ) (d : ℕ) : ℝ :=
  if d ∈ levelDivisors P z then
    (ArithmeticFunction.moebius d : ℝ) *
      (reciprocalSelbergTerm d * (reciprocalNat d)⁻¹) *
        restrictedSelbergG P z d / selbergG P z
  else 0

lemma one_mem_levelDivisors {P z : ℕ} (hP : P ≠ 0) (hz : 1 < z) :
    1 ∈ levelDivisors P z := by
  simp [levelDivisors, hP, hz]

lemma selbergG_pos {P z : ℕ} (hP : Squarefree P) (hz : 1 < z) : 0 < selbergG P z := by
  have hP0 := hP.ne_zero
  have hone : 1 ∈ levelDivisors P z := one_mem_levelDivisors hP0 hz
  let sieve := intervalSieve P 0 0 hP
  have hnonneg : ∀ d ∈ levelDivisors P z, 0 ≤ reciprocalSelbergTerm d := by
    intro d hd
    have hdP : d ∣ P := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    rw [← intervalSieve_selbergTerms P 0 0 hP]
    exact (sieve.selbergTerms_pos hdP).le
  have hle := single_le_sum hnonneg hone
  have : (1 : ℝ) ≤ selbergG P z := by
    simpa only [selbergG, reciprocalSelbergTerm_one] using hle
  linarith

lemma reciprocalSelbergTerm_isMultiplicative :
    reciprocalSelbergTerm.IsMultiplicative := by
  let sieve := intervalSieve 1 0 0 (by simp : Squarefree 1)
  rw [← intervalSieve_selbergTerms 1 0 0 (by simp : Squarefree 1)]
  exact sieve.selbergTerms_isMultiplicative

lemma reciprocalSelbergTerm_pos_of_dvd {P d : ℕ} (hP : Squarefree P) (hdP : d ∣ P) :
    0 < reciprocalSelbergTerm d := by
  let sieve := intervalSieve P 0 0 hP
  rw [← intervalSieve_selbergTerms P 0 0 hP]
  exact sieve.selbergTerms_pos hdP

lemma divisorFactor_eq_sum_divisors {P d : ℕ} (hP : Squarefree P) (hdP : d ∣ P) :
    reciprocalSelbergTerm d * (reciprocalNat d)⁻¹ =
      ∑ a ∈ d.divisors, reciprocalSelbergTerm a := by
  let sieve := intervalSieve P 0 0 hP
  have hsum := sieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP
  change (∑ a ∈ P.divisors, if a ∣ d then reciprocalSelbergTerm a else 0) =
    reciprocalSelbergTerm d * (reciprocalNat d)⁻¹ at hsum
  rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd hP.ne_zero hdP] at hsum
  exact hsum.symm

lemma reciprocalNat_mul_divisorFactor {P d : ℕ} (hP : Squarefree P) (hdP : d ∣ P) :
    reciprocalNat d * (reciprocalSelbergTerm d * (reciprocalNat d)⁻¹) =
      reciprocalSelbergTerm d := by
  let sieve := intervalSieve P 0 0 hP
  have hnu : reciprocalNat d ≠ 0 := by
    change sieve.nu d ≠ 0
    exact sieve.nu_ne_zero hdP
  field_simp

lemma fullSelbergG_eq_divisorFactor {P : ℕ} (hP : Squarefree P) :
    fullSelbergG P = reciprocalSelbergTerm P * (reciprocalNat P)⁻¹ := by
  exact (divisorFactor_eq_sum_divisors hP (dvd_refl P)).symm

lemma fullSelbergG_pos {P : ℕ} (hP : Squarefree P) : 0 < fullSelbergG P := by
  rw [fullSelbergG_eq_divisorFactor hP]
  exact mul_pos (reciprocalSelbergTerm_pos_of_dvd hP (dvd_refl P))
    (by
      rw [reciprocalNat_of_pos (Nat.pos_of_ne_zero hP.ne_zero), inv_inv]
      exact_mod_cast Nat.pos_of_ne_zero hP.ne_zero)

lemma fullSelbergG_mul {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hab : a.Coprime b) : fullSelbergG (a * b) = fullSelbergG a * fullSelbergG b := by
  have habSquarefree : Squarefree (a * b) := (Nat.squarefree_mul hab).2 ⟨ha, hb⟩
  have haPos := Nat.pos_of_ne_zero ha.ne_zero
  have hbPos := Nat.pos_of_ne_zero hb.ne_zero
  rw [fullSelbergG_eq_divisorFactor habSquarefree, fullSelbergG_eq_divisorFactor ha,
    fullSelbergG_eq_divisorFactor hb,
    reciprocalSelbergTerm_isMultiplicative.map_mul_of_coprime hab,
    reciprocalNat_isMultiplicative.map_mul_of_coprime hab]
  ring

lemma divisors_filter_not_prime_dvd {P p : ℕ} (hP : Squarefree P)
    (hp : p.Prime) (hpP : p ∣ P) :
    P.divisors.filter (fun d => ¬p ∣ d) = (P / p).divisors := by
  have hpPos := hp.pos
  have hsplit : p * (P / p) = P := Nat.mul_div_cancel' hpP
  have hcoprime : p.Coprime (P / p) := by
    apply Nat.coprime_of_squarefree_mul
    rw [hsplit]
    exact hP
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdP, hP0⟩, hpNotD⟩
    have hdp : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hpNotD).symm
    refine ⟨?_, (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd
      (Nat.pos_of_ne_zero hP.ne_zero) hpP) hp.pos))⟩
    apply hdp.dvd_of_dvd_mul_left
    rw [hsplit]
    exact hdP
  · rintro ⟨hdR, hR0⟩
    constructor
    · constructor
      · rw [← hsplit]
        exact dvd_mul_of_dvd_right hdR p
      · exact hP.ne_zero
    intro hpd
    exact hp.not_dvd_one (hcoprime.gcd_eq_one ▸
      Nat.dvd_gcd (dvd_refl p) (hpd.trans hdR))

lemma sum_prime_dvd_divisors {P p : ℕ} (hP : Squarefree P)
    (hp : p.Prime) (hpP : p ∣ P) :
    (∑ d ∈ P.divisors.filter (fun d => p ∣ d), reciprocalSelbergTerm d) =
      reciprocalNat p * fullSelbergG P := by
  let R := P / p
  have hpSquarefree : Squarefree p := hp.squarefree
  have hR : Squarefree R := Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hpP) hP
  have hsplit : p * R = P := Nat.mul_div_cancel' hpP
  have hcoprime : p.Coprime R := by
    apply Nat.coprime_of_squarefree_mul
    rw [hsplit]
    exact hP
  have hfullSplit : fullSelbergG P = fullSelbergG p * fullSelbergG R := by
    rw [← hsplit]
    exact fullSelbergG_mul hpSquarefree hR hcoprime
  have hexcluded :
      (∑ d ∈ P.divisors.filter (fun d => ¬p ∣ d), reciprocalSelbergTerm d) =
        fullSelbergG R := by
    rw [divisors_filter_not_prime_dvd hP hp hpP]
    rfl
  have hpartition := sum_filter_add_sum_filter_not P.divisors (fun d => p ∣ d)
    reciprocalSelbergTerm
  have hpFactor : fullSelbergG p = 1 + reciprocalSelbergTerm p := by
    rw [fullSelbergG, hp.divisors]
    rw [sum_insert (by simpa using Ne.symm hp.ne_one), sum_singleton,
      reciprocalSelbergTerm_one]
  have hreciprocal : reciprocalNat p * fullSelbergG p = reciprocalSelbergTerm p := by
    rw [fullSelbergG_eq_divisorFactor hpSquarefree]
    exact reciprocalNat_mul_divisorFactor hpSquarefree (dvd_refl p)
  rw [hexcluded] at hpartition
  change (∑ d ∈ P.divisors.filter (fun d => p ∣ d), reciprocalSelbergTerm d) +
    fullSelbergG R = fullSelbergG P at hpartition
  have hcontaining :
      (∑ d ∈ P.divisors.filter (fun d => p ∣ d), reciprocalSelbergTerm d) =
        reciprocalSelbergTerm p * fullSelbergG R := by
    rw [hfullSplit, hpFactor] at hpartition
    linarith
  rw [hfullSplit]
  calc
    (∑ d ∈ P.divisors.filter (fun d => p ∣ d), reciprocalSelbergTerm d) =
        reciprocalSelbergTerm p * fullSelbergG R := hcontaining
    _ = (reciprocalNat p * fullSelbergG p) * fullSelbergG R := by rw [hreciprocal]
    _ = reciprocalNat p * (fullSelbergG p * fullSelbergG R) := by ring

def selbergLogMoment (P : ℕ) : ℝ :=
  ∑ d ∈ P.divisors, reciprocalSelbergTerm d * Real.log d

def primeLogReciprocalSum (X : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE X, Real.log p / p

private lemma sum_primeLogIndicator_Icc (X : ℕ) :
    ∑ k ∈ Icc 0 X, (if k.Prime then Real.log k else 0) = Chebyshev.theta X := by
  rw [Chebyshev.theta_eq_sum_Icc]
  simp only [Nat.floor_natCast, sum_filter]

lemma primeLogReciprocalSum_eq_abel {X : ℕ} (hX : 1 ≤ X) :
    primeLogReciprocalSum X = Chebyshev.theta X / X +
      ∫ t in Set.Ioc (1 : ℝ) X, Chebyshev.theta ⌊t⌋₊ / t ^ 2 := by
  classical
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log k else 0
  have hdiff : ∀ t ∈ Set.Icc ((1 : ℕ) : ℝ) (X : ℝ),
      DifferentiableAt ℝ (fun x : ℝ => x⁻¹) t := by
    intro t ht
    norm_num at ht
    exact (hasDerivAt_inv (ne_of_gt (zero_lt_one.trans_le ht.1))).differentiableAt
  have hint : MeasureTheory.IntegrableOn (deriv (fun x : ℝ => x⁻¹))
      (Set.Icc ((1 : ℕ) : ℝ) (X : ℝ)) := by
    have hcontinuous : ContinuousOn (fun x : ℝ => -(x ^ 2)⁻¹)
        (Set.Icc ((1 : ℕ) : ℝ) (X : ℝ)) := by
      exact ((continuousOn_id.pow 2).inv₀ fun x (hx : x ∈ Set.Icc ((1 : ℕ) : ℝ) (X : ℝ)) => by
        norm_num at hx
        exact pow_ne_zero 2 (ne_of_gt (zero_lt_one.trans_le hx.1))).neg
    simpa only [deriv_inv'] using hcontinuous.integrableOn_Icc
  have hab := sum_mul_eq_sub_sub_integral_mul' (f := fun x : ℝ => x⁻¹) c hX hdiff hint
  have hsets : Nat.primesLE X = (Ioc 1 X).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hpX, hp⟩
      exact ⟨⟨hp.one_lt, hpX⟩, hp⟩
    · rintro ⟨⟨hp1, hpX⟩, hp⟩
      exact ⟨hpX, hp⟩
  rw [show primeLogReciprocalSum X =
      ∑ k ∈ Ioc 1 X, (k : ℝ)⁻¹ * c k by
        rw [primeLogReciprocalSum, hsets]
        rw [sum_filter]
        apply sum_congr rfl
        intro k hk
        by_cases hp : k.Prime <;> simp [c, hp, div_eq_mul_inv, mul_comm]]
  rw [hab, sum_primeLogIndicator_Icc, sum_primeLogIndicator_Icc]
  have hIntegral :
      (∫ t in Set.Ioc ((1 : ℕ) : ℝ) (X : ℝ),
        deriv (fun x : ℝ => x⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) =
          -(∫ t in Set.Ioc ((1 : ℕ) : ℝ) (X : ℝ),
            Chebyshev.theta ⌊t⌋₊ / t ^ 2) := by
    rw [← MeasureTheory.integral_neg]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    rw [show ∑ k ∈ Icc 0 ⌊t⌋₊, c k = Chebyshev.theta ⌊t⌋₊ by
      exact sum_primeLogIndicator_Icc _]
    simp only [deriv_inv']
    ring
  norm_num at hIntegral ⊢
  rw [hIntegral]
  ring

lemma theta_div_sq_le {T : ℕ} {t : ℝ} (hT : 1 ≤ T) (ht : (T : ℝ) ≤ t) :
    Chebyshev.theta ⌊t⌋₊ / t ^ 2 ≤ Real.log 4 / t := by
  have hTPos : (0 : ℝ) < T := by exact_mod_cast (Nat.zero_lt_one.trans_le hT)
  have htPos : 0 < t := hTPos.trans_le ht
  have hfloorNonneg : (0 : ℝ) ≤ ⌊t⌋₊ := by positivity
  have htheta := Chebyshev.theta_le_log4_mul_x hfloorNonneg
  have hfloorLe : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le htPos.le
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc
    Chebyshev.theta ⌊t⌋₊ / t ^ 2 ≤
        (Real.log 4 * (⌊t⌋₊ : ℝ)) / t ^ 2 :=
      div_le_div_of_nonneg_right htheta (sq_nonneg t)
    _ ≤ (Real.log 4 * t) / t ^ 2 := by gcongr
    _ = Real.log 4 / t := by field_simp

lemma theta_integral_le {X : ℕ} (hX : 1 ≤ X) :
    (∫ t in Set.Ioc (1 : ℝ) X, Chebyshev.theta ⌊t⌋₊ / t ^ 2) ≤
      Real.log 4 * Real.log X := by
  classical
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log k else 0
  have hXReal : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hbaseIntegrable : MeasureTheory.IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹)
      (Set.Icc (1 : ℝ) X) := by
    exact ((continuousOn_id.pow 2).inv₀ fun t (ht : t ∈ Set.Icc (1 : ℝ) X) => pow_ne_zero 2
      (ne_of_gt (zero_lt_one.trans_le ht.1))).integrableOn_Icc
  have hthetaIntegrable : MeasureTheory.IntegrableOn
      (fun t : ℝ => Chebyshev.theta ⌊t⌋₊ / t ^ 2) (Set.Icc (1 : ℝ) X) := by
    have hsum := integrableOn_mul_sum_Icc c (m := 0) (by norm_num : (0 : ℝ) ≤ 1)
      hbaseIntegrable
    apply hsum.congr_fun _ measurableSet_Icc
    intro t ht
    change (t ^ 2)⁻¹ * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
      Chebyshev.theta ⌊t⌋₊ / t ^ 2
    rw [show ∑ k ∈ Icc 0 ⌊t⌋₊, c k = Chebyshev.theta ⌊t⌋₊ by
      exact sum_primeLogIndicator_Icc _]
    ring
  have hthetaInterval : IntervalIntegrable
      (fun t : ℝ => Chebyshev.theta ⌊t⌋₊ / t ^ 2)
      MeasureTheory.volume 1 X := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hXReal]
    exact hthetaIntegrable
  have hmajorInterval : IntervalIntegrable (fun t : ℝ => Real.log 4 / t)
      MeasureTheory.volume 1 X := by
    exact (continuousOn_const.div continuousOn_id (fun t (ht : t ∈ Set.Icc (1 : ℝ) X) =>
      ne_of_gt (zero_lt_one.trans_le ht.1))).intervalIntegrable_of_Icc hXReal
  rw [← intervalIntegral.integral_of_le hXReal]
  calc
    (∫ t in (1 : ℝ)..X, Chebyshev.theta ⌊t⌋₊ / t ^ 2) ≤
        ∫ t in (1 : ℝ)..X, Real.log 4 / t := by
      exact intervalIntegral.integral_mono_on hXReal hthetaInterval hmajorInterval
        fun t ht => theta_div_sq_le (T := 1) (by norm_num) (by simpa using ht.1)
    _ = Real.log 4 * Real.log X := by
      rw [show (fun t : ℝ => Real.log 4 / t) = fun t => Real.log 4 * t⁻¹ by
        funext t; ring]
      rw [intervalIntegral.integral_const_mul]
      rw [integral_inv_of_pos (by norm_num : (0 : ℝ) < 1)
        (by exact_mod_cast (Nat.zero_lt_one.trans_le hX) : (0 : ℝ) < X)]
      simp

lemma primeLogReciprocalSum_le_four_log {X : ℕ} (hX : 3 ≤ X) :
    primeLogReciprocalSum X ≤ 4 * Real.log X := by
  have hX1 : 1 ≤ X := hX.trans' (by norm_num)
  rw [primeLogReciprocalSum_eq_abel hX1]
  have htheta := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ X by positivity)
  have hXPos : (0 : ℝ) < X := by exact_mod_cast (Nat.zero_lt_of_lt hX)
  have hendpoint : Chebyshev.theta X / X ≤ Real.log 4 := by
    calc
      Chebyshev.theta X / X ≤ (Real.log 4 * X) / X :=
        div_le_div_of_nonneg_right htheta hXPos.le
      _ = Real.log 4 := by field_simp
  have hintegral := theta_integral_le hX1
  have hlogX : 1 ≤ Real.log X := by
    have hlog3 : 1 ≤ Real.log (3 : ℝ) := by
      rw [← Real.exp_le_exp]
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      exact Real.exp_one_lt_three.le
    exact hlog3.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_lt_d9]
  have hlogXNonneg : 0 ≤ Real.log X := le_trans (by norm_num) hlogX
  calc
    Chebyshev.theta X / X +
        ∫ t in Set.Ioc (1 : ℝ) X, Chebyshev.theta ⌊t⌋₊ / t ^ 2 ≤
        Real.log 4 + Real.log 4 * Real.log X := add_le_add hendpoint hintegral
    _ ≤ 2 + 2 * Real.log X := by gcongr
    _ ≤ 4 * Real.log X := by linarith

lemma log_eq_sum_primeFactors {d : ℕ} (hd : Squarefree d) :
    Real.log d = ∑ p ∈ d.primeFactors, Real.log p := by
  calc
    Real.log d = Real.log (∏ p ∈ d.primeFactors, (p : ℝ)) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
    _ = ∑ p ∈ d.primeFactors, Real.log p := by
      exact Real.log_prod fun p hp => by
        exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne'

lemma sum_primeFactors_eq_sum_filter {P d : ℕ} (hP : Squarefree P) (hdP : d ∣ P) :
    (∑ p ∈ d.primeFactors, Real.log p) =
      ∑ p ∈ P.primeFactors, if p ∣ d then Real.log p else 0 := by
  rw [← sum_filter]
  apply sum_congr
  · ext p
    simp only [mem_filter]
    rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
    have hd0 := ne_zero_of_dvd_ne_zero hP.ne_zero hdP
    constructor
    · rintro ⟨hp, hpd, hdne⟩
      exact ⟨⟨hp, hpd.trans hdP, hP.ne_zero⟩, hpd⟩
    · rintro ⟨⟨hp, hpP, hPne⟩, hpd⟩
      exact ⟨hp, hpd, hd0⟩
  · intro p hp
    rfl

lemma selbergLogMoment_eq {P : ℕ} (hP : Squarefree P) :
    selbergLogMoment P = fullSelbergG P *
      ∑ p ∈ P.primeFactors, Real.log p * reciprocalNat p := by
  calc
    selbergLogMoment P = ∑ d ∈ P.divisors, ∑ p ∈ P.primeFactors,
        if p ∣ d then reciprocalSelbergTerm d * Real.log p else 0 := by
      apply sum_congr rfl
      intro d hd
      have hdP : d ∣ P := Nat.dvd_of_mem_divisors hd
      rw [log_eq_sum_primeFactors (Squarefree.squarefree_of_dvd hdP hP),
        sum_primeFactors_eq_sum_filter hP hdP, mul_sum]
      apply sum_congr rfl
      intro p hp
      split_ifs <;> ring
    _ = ∑ p ∈ P.primeFactors, ∑ d ∈ P.divisors,
        if p ∣ d then reciprocalSelbergTerm d * Real.log p else 0 := by
      rw [sum_comm]
    _ = ∑ p ∈ P.primeFactors,
        Real.log p *
          ∑ d ∈ P.divisors.filter (fun d => p ∣ d), reciprocalSelbergTerm d := by
      apply sum_congr rfl
      intro p hp
      rw [← sum_filter, mul_sum]
      apply sum_congr rfl
      intro d hd
      ring
    _ = ∑ p ∈ P.primeFactors,
        Real.log p * (reciprocalNat p * fullSelbergG P) := by
      apply sum_congr rfl
      intro p hp
      rw [sum_prime_dvd_divisors hP (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)]
    _ = fullSelbergG P *
        ∑ p ∈ P.primeFactors, Real.log p * reciprocalNat p := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      ring

lemma primeFactor_log_reciprocal_sum_le {P T : ℕ} (hT : 3 ≤ T)
    (hprime : ∀ p ∈ P.primeFactors, p ≤ T) :
    (∑ p ∈ P.primeFactors, Real.log p * reciprocalNat p) ≤ 4 * Real.log T := by
  have hsubset : P.primeFactors ⊆ Nat.primesLE T := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨hprime p hp, Nat.prime_of_mem_primeFactors hp⟩
  calc
    (∑ p ∈ P.primeFactors, Real.log p * reciprocalNat p) =
        ∑ p ∈ P.primeFactors, Real.log p / p := by
      apply sum_congr rfl
      intro p hp
      rw [reciprocalNat_of_pos (Nat.pos_of_mem_primeFactors hp)]
      ring
    _ ≤ ∑ p ∈ Nat.primesLE T, Real.log p / p := by
      apply sum_le_sum_of_subset_of_nonneg hsubset
      intro p hpT hpNot
      have hp := (Nat.mem_primesLE.mp hpT).2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (by positivity)
    _ = primeLogReciprocalSum T := rfl
    _ ≤ 4 * Real.log T := primeLogReciprocalSum_le_four_log hT

def tailSelbergG (P z : ℕ) : ℝ :=
  ∑ d ∈ P.divisors.filter (fun d => z ≤ d), reciprocalSelbergTerm d

lemma fullSelbergG_eq_level_add_tail (P z : ℕ) :
    fullSelbergG P = selbergG P z + tailSelbergG P z := by
  have hsplit := sum_filter_add_sum_filter_not P.divisors (fun d => d < z)
    reciprocalSelbergTerm
  change selbergG P z +
    (∑ d ∈ P.divisors.filter (fun d => ¬d < z), reciprocalSelbergTerm d) =
      fullSelbergG P at hsplit
  rw [← hsplit]
  congr 2
  ext d
  simp

lemma tailSelbergG_nonneg {P z : ℕ} (hP : Squarefree P) : 0 ≤ tailSelbergG P z := by
  apply sum_nonneg
  intro d hd
  have hdP : d ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
  exact (reciprocalSelbergTerm_pos_of_dvd hP hdP).le

lemma tail_mul_log_le_moment {P z : ℕ} (hP : Squarefree P) (hz : 0 < z) :
    tailSelbergG P z * Real.log z ≤ selbergLogMoment P := by
  calc
    tailSelbergG P z * Real.log z =
        ∑ d ∈ P.divisors.filter (fun d => z ≤ d),
          reciprocalSelbergTerm d * Real.log z := by
      rw [tailSelbergG, sum_mul]
    _ ≤ ∑ d ∈ P.divisors.filter (fun d => z ≤ d),
        reciprocalSelbergTerm d * Real.log d := by
      apply sum_le_sum
      intro d hd
      have hdP : d ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
      have hterm := (reciprocalSelbergTerm_pos_of_dvd hP hdP).le
      gcongr
      exact (mem_filter.mp hd).2
    _ ≤ ∑ d ∈ P.divisors, reciprocalSelbergTerm d * Real.log d := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro d hdPfin hdNot
      have hdPos : 0 < d := Nat.pos_of_mem_divisors hdPfin
      exact mul_nonneg (reciprocalSelbergTerm_pos_of_dvd hP
        (Nat.dvd_of_mem_divisors hdPfin)).le (Real.log_nonneg (by exact_mod_cast hdPos))
    _ = selbergLogMoment P := rfl

lemma fullSelbergG_le_two_mul_level {P T : ℕ} (hP : Squarefree P)
    (hT : 3 ≤ T) (hprime : ∀ p ∈ P.primeFactors, p ≤ T) :
    fullSelbergG P ≤ 2 * selbergG P (T ^ 25) := by
  have hTPos : 0 < T := Nat.zero_lt_of_lt hT
  have hlogT : 0 < Real.log T := Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hT))
  have hfullPos := fullSelbergG_pos hP
  have htailNonneg := tailSelbergG_nonneg (z := T ^ 25) hP
  have hmoment := tail_mul_log_le_moment hP (pow_pos hTPos 25)
  have hprimeSum := primeFactor_log_reciprocal_sum_le hT hprime
  have hmomentUpper : selbergLogMoment P ≤ fullSelbergG P * (4 * Real.log T) := by
    rw [selbergLogMoment_eq hP]
    gcongr
  have hlogPow : Real.log ((T ^ 25 : ℕ) : ℝ) = 25 * Real.log T := by
    push_cast
    rw [Real.log_pow]
    norm_num
  rw [hlogPow] at hmoment
  have hscaled : tailSelbergG P (T ^ 25) * 25 ≤ fullSelbergG P * 4 := by
    apply le_of_mul_le_mul_right _ hlogT
    calc
      tailSelbergG P (T ^ 25) * 25 * Real.log T =
          tailSelbergG P (T ^ 25) * (25 * Real.log T) := by ring
      _ ≤ selbergLogMoment P := hmoment
      _ ≤ fullSelbergG P * (4 * Real.log T) := hmomentUpper
      _ = fullSelbergG P * 4 * Real.log T := by ring
  have htailHalf : 2 * tailSelbergG P (T ^ 25) ≤ fullSelbergG P := by
    nlinarith
  rw [fullSelbergG_eq_level_add_tail P (T ^ 25)] at htailHalf ⊢
  nlinarith

lemma fullSelbergG_eq_prod_primeFactors {P : ℕ} (hP : Squarefree P) :
    fullSelbergG P = ∏ p ∈ P.primeFactors, fullSelbergG p := by
  rw [fullSelbergG_eq_divisorFactor hP,
    ← reciprocalSelbergTerm_isMultiplicative.prod_primeFactors hP,
    ← reciprocalNat_isMultiplicative.prod_primeFactors hP]
  calc
    (∏ p ∈ P.primeFactors, reciprocalSelbergTerm p) *
        (∏ p ∈ P.primeFactors, reciprocalNat p)⁻¹ =
      ∏ p ∈ P.primeFactors, reciprocalSelbergTerm p * (reciprocalNat p)⁻¹ := by
        rw [prod_mul_distrib, prod_inv_distrib]
    _ = ∏ p ∈ P.primeFactors, fullSelbergG p := by
      apply prod_congr rfl
      intro p hp
      rw [fullSelbergG_eq_divisorFactor (Nat.prime_of_mem_primeFactors hp).squarefree]

lemma fullSelbergG_prime {p : ℕ} (hp : p.Prime) :
    fullSelbergG p = (p : ℝ) / (p - 1 : ℕ) := by
  rw [fullSelbergG_eq_divisorFactor hp.squarefree]
  rw [reciprocalSelbergTerm, ArithmeticFunction.pmul_apply,
    ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero]
  simp [reciprocalNat, hp.ne_zero, hp.primeFactors]
  rw [Nat.cast_sub hp.one_le]
  field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
  norm_num

lemma prod_Icc_div_pred {T : ℕ} (hT : 1 ≤ T) :
    (∏ n ∈ Icc 2 T, (n : ℝ) / (n - 1 : ℕ)) = T := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ T hT ih =>
      rw [prod_Icc_succ_top (by omega), ih]
      rw [Nat.add_sub_cancel]
      field_simp [show (T : ℝ) ≠ 0 by
        exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_one.trans_le hT))]

lemma fullSelbergG_le_cutoff {P T : ℕ} (hP : Squarefree P) (hT : 1 ≤ T)
    (hprime : ∀ p ∈ P.primeFactors, p ≤ T) :
    fullSelbergG P ≤ T := by
  have hsubset : P.primeFactors ⊆ Icc 2 T := by
    intro p hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le, hprime p hp⟩
  calc
    fullSelbergG P = ∏ p ∈ P.primeFactors, fullSelbergG p :=
      fullSelbergG_eq_prod_primeFactors hP
    _ = ∏ p ∈ P.primeFactors, (p : ℝ) / (p - 1 : ℕ) := by
      apply prod_congr rfl
      intro p hp
      exact fullSelbergG_prime (Nat.prime_of_mem_primeFactors hp)
    _ ≤ ∏ n ∈ Icc 2 T, (n : ℝ) / (n - 1 : ℕ) := by
      apply prod_le_prod_of_subset_of_one_le₀ hsubset
      · intro p hp
        positivity
      · intro n hn hnNot
        have hnTwo := (mem_Icc.mp hn).1
        rw [one_le_div₀ (by exact_mod_cast (show 0 < n - 1 by omega))]
        exact_mod_cast Nat.sub_le n 1
    _ = T := prod_Icc_div_pred hT

lemma restrictedSelbergG_nonneg {P z d : ℕ} (hP : Squarefree P) :
    0 ≤ restrictedSelbergG P z d := by
  apply sum_nonneg
  intro m hm
  have hmP : m ∣ P := by
    exact (Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
  exact (reciprocalSelbergTerm_pos_of_dvd hP hmP).le

lemma divisorFactor_nonneg {P d : ℕ} (hP : Squarefree P) (hdP : d ∣ P) :
    0 ≤ reciprocalSelbergTerm d * (reciprocalNat d)⁻¹ := by
  rw [divisorFactor_eq_sum_divisors hP hdP]
  apply sum_nonneg
  intro a ha
  exact (reciprocalSelbergTerm_pos_of_dvd hP
    ((Nat.dvd_of_mem_divisors ha).trans hdP)).le

def divisorCoprimePairs (P z d : ℕ) : Finset (ℕ × ℕ) :=
  d.divisors ×ˢ coprimeLevelDivisors P z d

def divisorCoprimeProducts (P z d : ℕ) : Finset ℕ :=
  (divisorCoprimePairs P z d).image fun am => am.1 * am.2

lemma divisorCoprime_mul_injOn {P z d : ℕ} (hP : Squarefree P) (hdP : d ∣ P) :
    Set.InjOn (fun am : ℕ × ℕ => am.1 * am.2) (divisorCoprimePairs P z d) := by
  intro am₁ ham₁ am₂ ham₂ heq
  rcases am₁ with ⟨a₁, m₁⟩
  rcases am₂ with ⟨a₂, m₂⟩
  change a₁ * m₁ = a₂ * m₂ at heq
  change (a₁, m₁) ∈ divisorCoprimePairs P z d at ham₁
  change (a₂, m₂) ∈ divisorCoprimePairs P z d at ham₂
  simp only [divisorCoprimePairs, mem_product] at ham₁ ham₂
  have ha₁d : a₁ ∣ d := Nat.dvd_of_mem_divisors ham₁.1
  have ha₂d : a₂ ∣ d := Nat.dvd_of_mem_divisors ham₂.1
  have hm₁cop : d.Coprime m₁ := (mem_filter.mp ham₁.2).2.1
  have hm₂cop : d.Coprime m₂ := (mem_filter.mp ham₂.2).2.1
  have hgcd₁ : (a₁ * m₁).gcd d = a₁ := by
    simpa [mul_comm] using Nat.gcd_mul_of_coprime_of_dvd hm₁cop.symm ha₁d
  have hgcd₂ : (a₂ * m₂).gcd d = a₂ := by
    simpa [mul_comm] using Nat.gcd_mul_of_coprime_of_dvd hm₂cop.symm ha₂d
  have ha : a₁ = a₂ := by
    rw [← hgcd₁, ← hgcd₂]
    exact congrArg (fun n : ℕ => Nat.gcd n d) heq
  subst a₂
  have ha₁P : a₁ ∣ P := ha₁d.trans hdP
  have ha₁pos : 0 < a₁ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero ha₁P)
  have hm : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left ha₁pos heq
  subst m₂
  rfl

lemma divisorCoprimeProducts_subset {P z d : ℕ} (hP : Squarefree P) (hdP : d ∣ P) :
    divisorCoprimeProducts P z d ⊆ levelDivisors P z := by
  intro e he
  obtain ⟨⟨a, m⟩, ham, rfl⟩ := mem_image.mp he
  simp only [divisorCoprimePairs, mem_product] at ham
  have haD : a ∣ d := Nat.dvd_of_mem_divisors ham.1
  have hmData := mem_filter.mp ham.2
  have hmLevel := mem_filter.mp hmData.1
  have hmP : m ∣ P := (Nat.mem_divisors.mp hmLevel.1).1
  have hamCoprime : a.Coprime m := hmData.2.1.coprime_dvd_left haD
  have hamP : a * m ∣ P :=
    hamCoprime.mul_dvd_of_dvd_of_dvd (haD.trans hdP) hmP
  apply mem_filter.mpr
  constructor
  · exact Nat.mem_divisors.mpr ⟨hamP, hP.ne_zero⟩
  have haLeD : a ≤ d := Nat.le_of_dvd
    (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero hdP)) haD
  exact (Nat.mul_le_mul_right m haLeD).trans_lt (by simpa [mul_comm] using hmData.2.2)

lemma divisorFactor_mul_restricted_le_selbergG {P z d : ℕ}
    (hP : Squarefree P) (hdP : d ∣ P) :
    (reciprocalSelbergTerm d * (reciprocalNat d)⁻¹) * restrictedSelbergG P z d ≤
      selbergG P z := by
  rw [divisorFactor_eq_sum_divisors hP hdP]
  simp only [restrictedSelbergG, sum_mul, mul_sum]
  let pairs := divisorCoprimePairs P z d
  have hpairSum :
      (∑ a ∈ d.divisors, ∑ m ∈ coprimeLevelDivisors P z d,
        reciprocalSelbergTerm a * reciprocalSelbergTerm m) =
        ∑ am ∈ pairs, reciprocalSelbergTerm (am.1 * am.2) := by
    dsimp only [pairs, divisorCoprimePairs]
    rw [sum_product]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro m hm
    exact (reciprocalSelbergTerm_isMultiplicative.map_mul_of_coprime
      ((mem_filter.mp hm).2.1.coprime_dvd_left
        (Nat.dvd_of_mem_divisors ha))).symm
  rw [sum_comm]
  rw [hpairSum]
  have hImage :
      (∑ e ∈ divisorCoprimeProducts P z d, reciprocalSelbergTerm e) =
        ∑ am ∈ divisorCoprimePairs P z d,
          reciprocalSelbergTerm (am.1 * am.2) := by
    exact sum_image (f := reciprocalSelbergTerm) (divisorCoprime_mul_injOn hP hdP)
  rw [← hImage]
  change (∑ e ∈ divisorCoprimeProducts P z d, reciprocalSelbergTerm e) ≤
    ∑ e ∈ levelDivisors P z, reciprocalSelbergTerm e
  apply sum_le_sum_of_subset_of_nonneg (divisorCoprimeProducts_subset hP hdP)
  intro e heLevel heNot
  have heP : e ∣ P := (Nat.mem_divisors.mp (mem_filter.mp heLevel).1).1
  exact (reciprocalSelbergTerm_pos_of_dvd hP heP).le

lemma abs_optimalWeight_le_one {P z d : ℕ} (hP : Squarefree P) (hz : 1 < z) :
    |optimalWeight P z d| ≤ 1 := by
  by_cases hd : d ∈ levelDivisors P z
  · rw [optimalWeight, if_pos hd]
    have hdP : d ∣ P := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    have hdSquarefree := Squarefree.squarefree_of_dvd hdP hP
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hdSquarefree
    have hfactor := divisorFactor_nonneg hP hdP
    have hrestricted := restrictedSelbergG_nonneg (z := z) (d := d) hP
    have hG := selbergG_pos hP hz
    rw [abs_div, abs_mul, abs_mul, hmu, one_mul, abs_of_nonneg hfactor,
      abs_of_nonneg hrestricted, abs_of_pos hG]
    rw [div_le_one hG]
    exact divisorFactor_mul_restricted_le_selbergG hP hdP
  · simp [optimalWeight, hd]

lemma coprimeLevelDivisors_one (P z : ℕ) :
    coprimeLevelDivisors P z 1 = levelDivisors P z := by
  ext m
  simp [coprimeLevelDivisors, levelDivisors]

lemma optimalWeight_one {P z : ℕ} (hP : Squarefree P) (hz : 1 < z) :
    optimalWeight P z 1 = 1 := by
  rw [optimalWeight, if_pos (one_mem_levelDivisors hP.ne_zero hz)]
  rw [restrictedSelbergG, coprimeLevelDivisors_one]
  simp only [selbergG, ArithmeticFunction.moebius_apply_one]
  have hG := (selbergG_pos hP hz).ne'
  rw [reciprocalSelbergTerm_one]
  simp only [reciprocalNat, ArithmeticFunction.coe_mk, one_ne_zero, ↓reduceIte, Nat.cast_one,
    inv_one, Int.cast_one, one_mul]
  change selbergG P z / selbergG P z = 1
  exact div_self hG

lemma sum_levelDivisors_filter_dvd_eq {P z l : ℕ} (hP : Squarefree P) (hlP : l ∣ P)
    (f : ℕ → ℝ) :
    (∑ d ∈ (levelDivisors P z).filter fun d => l ∣ d, f d) =
      ∑ k ∈ coprimeLevelDivisors P z l, f (l * k) := by
  have hlPos : 0 < l := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero hlP)
  apply sum_bij (fun d _ => d / l)
  · intro d hd
    have hdData := mem_filter.mp hd
    have hdLevel := mem_filter.mp hdData.1
    have hld := hdData.2
    have hdl : l * (d / l) = d := Nat.mul_div_cancel' hld
    apply mem_filter.mpr
    constructor
    · apply mem_filter.mpr
      constructor
      · exact Nat.mem_divisors.mpr
          ⟨(Nat.div_dvd_of_dvd hld).trans (Nat.dvd_of_mem_divisors hdLevel.1), hP.ne_zero⟩
      · exact (Nat.div_le_self d l).trans_lt hdLevel.2
    constructor
    · exact Nat.coprime_of_squarefree_mul (by
        rw [hdl]
        exact Squarefree.squarefree_of_dvd
          (Nat.dvd_of_mem_divisors hdLevel.1) hP)
    · simpa [hdl] using hdLevel.2
  · intro d₁ hd₁ d₂ hd₂ heq
    have hld₁ := (mem_filter.mp hd₁).2
    have hld₂ := (mem_filter.mp hd₂).2
    calc
      d₁ = l * (d₁ / l) := (Nat.mul_div_cancel' hld₁).symm
      _ = l * (d₂ / l) := by rw [heq]
      _ = d₂ := Nat.mul_div_cancel' hld₂
  · intro k hk
    have hkData := mem_filter.mp hk
    have hkLevel := mem_filter.mp hkData.1
    refine ⟨l * k, ?_, ?_⟩
    · apply mem_filter.mpr
      constructor
      · apply mem_filter.mpr
        constructor
        · exact Nat.mem_divisors.mpr
            ⟨hkData.2.1.mul_dvd_of_dvd_of_dvd hlP
              (Nat.dvd_of_mem_divisors hkLevel.1), hP.ne_zero⟩
        · exact hkData.2.2
      · exact dvd_mul_right l k
    · rw [Nat.mul_div_cancel_left k hlPos]
  · intro d hd
    congr 1
    exact (Nat.mul_div_cancel' (mem_filter.mp hd).2).symm

def convolutionSource (P z l : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (coprimeLevelDivisors P z l).sigma fun k => coprimeLevelDivisors P z (l * k)

def convolutionTarget (P z l : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (coprimeLevelDivisors P z l).sigma fun e => e.divisorsAntidiagonal

def convolutionReindex : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ × ℕ) :=
  fun km => ⟨km.1 * km.2, (km.1, km.2)⟩

lemma convolutionReindex_mem {P z l : ℕ} (hP : Squarefree P) (hlP : l ∣ P)
    {km : Σ _ : ℕ, ℕ} (hkm : km ∈ convolutionSource P z l) :
    convolutionReindex km ∈ convolutionTarget P z l := by
  rcases km with ⟨k, m⟩
  simp only [convolutionSource, mem_sigma] at hkm
  have hkData := mem_filter.mp hkm.1
  have hkLevel := mem_filter.mp hkData.1
  have hmData := mem_filter.mp hkm.2
  have hmLevel := mem_filter.mp hmData.1
  have hkP : k ∣ P := Nat.dvd_of_mem_divisors hkLevel.1
  have hmP : m ∣ P := Nat.dvd_of_mem_divisors hmLevel.1
  have hkmCoprime : k.Coprime m := hmData.2.1.coprime_dvd_left (dvd_mul_left k l)
  have hkmP : k * m ∣ P := hkmCoprime.mul_dvd_of_dvd_of_dvd hkP hmP
  have hlPos : 0 < l := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero hlP)
  have hkmLt : k * m < z := by
    exact (Nat.le_mul_of_pos_left (k * m) hlPos).trans_lt (by
      simpa [mul_assoc] using hmData.2.2)
  have hlmCoprime : l.Coprime m := hmData.2.1.coprime_dvd_left (dvd_mul_right l k)
  have hlkmCoprime : l.Coprime (k * m) := hkData.2.1.mul_right hlmCoprime
  apply mem_sigma.mpr
  constructor
  · apply mem_filter.mpr
    constructor
    · apply mem_filter.mpr
      exact ⟨Nat.mem_divisors.mpr ⟨hkmP, hP.ne_zero⟩, hkmLt⟩
    refine ⟨hlkmCoprime, ?_⟩
    change l * (k * m) < z
    simpa [mul_assoc] using hmData.2.2
  · exact Nat.mem_divisorsAntidiagonal.mpr
      ⟨rfl, Nat.mul_ne_zero
        (ne_zero_of_dvd_ne_zero hP.ne_zero hkP)
        (ne_zero_of_dvd_ne_zero hP.ne_zero hmP)⟩

lemma convolutionReindex_injOn (P z l : ℕ) :
    Set.InjOn convolutionReindex (convolutionSource P z l) := by
  intro km₁ hkm₁ km₂ hkm₂ heq
  rcases km₁ with ⟨k₁, m₁⟩
  rcases km₂ with ⟨k₂, m₂⟩
  change (⟨k₁ * m₁, (k₁, m₁)⟩ : Σ _ : ℕ, ℕ × ℕ) =
    ⟨k₂ * m₂, (k₂, m₂)⟩ at heq
  have hpairs : (k₁, m₁) = (k₂, m₂) := congrArg Sigma.snd heq
  cases hpairs
  rfl

lemma convolutionReindex_surj {P z l : ℕ} (hP : Squarefree P)
    {target : Σ _ : ℕ, ℕ × ℕ} (htarget : target ∈ convolutionTarget P z l) :
    ∃ source ∈ convolutionSource P z l, convolutionReindex source = target := by
  rcases target with ⟨e, ⟨k, m⟩⟩
  simp only [convolutionTarget, mem_sigma] at htarget
  have heData := mem_filter.mp htarget.1
  have heLevel := mem_filter.mp heData.1
  have heP : e ∣ P := Nat.dvd_of_mem_divisors heLevel.1
  have heSquarefree := Squarefree.squarefree_of_dvd heP hP
  have hkm := Nat.mem_divisorsAntidiagonal.mp htarget.2
  have heEq : k * m = e := hkm.1
  have hkmCoprime : k.Coprime m := by
    apply Nat.coprime_of_squarefree_mul
    rw [heEq]
    exact heSquarefree
  have hkP : k ∣ P := (dvd_mul_right k m).trans (heEq ▸ heP)
  have hmP : m ∣ P := (dvd_mul_left m k).trans (heEq ▸ heP)
  have hkPos : 0 < k := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero hkP)
  have hmPos : 0 < m := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero hmP)
  have hkLt : k < z := (Nat.le_mul_of_pos_right k hmPos).trans_lt (heEq ▸ heLevel.2)
  have hmLt : m < z := (Nat.le_mul_of_pos_left m hkPos).trans_lt (heEq ▸ heLevel.2)
  have hleCoprime : l.Coprime (k * m) := by rw [heEq]; exact heData.2.1
  have hlkCoprime : l.Coprime k := hleCoprime.coprime_dvd_right (dvd_mul_right k m)
  have hlmCoprime : l.Coprime m := hleCoprime.coprime_dvd_right (dvd_mul_left m k)
  have hlkmLt : l * k < z :=
    (Nat.mul_le_mul_left l (Nat.le_mul_of_pos_right k hmPos)).trans_lt
      (by simpa [heEq] using heData.2.2)
  have hlk_m_Coprime : (l * k).Coprime m := hlmCoprime.mul_left hkmCoprime
  refine ⟨⟨k, m⟩, ?_, ?_⟩
  · apply mem_sigma.mpr
    constructor
    · apply mem_filter.mpr
      exact ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hkP, hP.ne_zero⟩, hkLt⟩,
        hlkCoprime, hlkmLt⟩
    · apply mem_filter.mpr
      exact ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hmP, hP.ne_zero⟩, hmLt⟩,
        hlk_m_Coprime, by simpa [mul_assoc, heEq] using heData.2.2⟩
  · cases heEq
    rfl

lemma convolution_double_sum_reindex {P z l : ℕ} (hP : Squarefree P) (hlP : l ∣ P) :
    (∑ k ∈ coprimeLevelDivisors P z l,
      ∑ m ∈ coprimeLevelDivisors P z (l * k),
        (ArithmeticFunction.moebius k : ℝ) *
          reciprocalSelbergTerm k * reciprocalSelbergTerm m) =
      ∑ e ∈ coprimeLevelDivisors P z l, ∑ km ∈ e.divisorsAntidiagonal,
        (ArithmeticFunction.moebius km.1 : ℝ) *
          reciprocalSelbergTerm km.1 * reciprocalSelbergTerm km.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply sum_bij (fun source _ => convolutionReindex source)
  · intro source hsource
    exact convolutionReindex_mem hP hlP hsource
  · intro source₁ hsource₁ source₂ hsource₂ heq
    exact convolutionReindex_injOn P z l hsource₁ hsource₂ heq
  · intro target htarget
    obtain ⟨source, hsource, heq⟩ := convolutionReindex_surj hP htarget
    exact ⟨source, hsource, heq⟩
  · intro source hsource
    rfl

lemma sum_divisors_moebius_real (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) =
      if n = 1 then 1 else 0 := by
  calc
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) =
        ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.zeta) n := by
      rw [ArithmeticFunction.coe_mul_zeta_apply]
      apply sum_congr rfl
      intro d hd
      rfl
    _ = (1 : ArithmeticFunction ℝ) n := by
      rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]
    _ = if n = 1 then 1 else 0 := by simp [ArithmeticFunction.one_apply]

lemma sum_antidiagonal_moebius_term {P e : ℕ} (hP : Squarefree P) (heP : e ∣ P) :
    (∑ km ∈ e.divisorsAntidiagonal,
      (ArithmeticFunction.moebius km.1 : ℝ) *
        reciprocalSelbergTerm km.1 * reciprocalSelbergTerm km.2) =
      reciprocalSelbergTerm e * (if e = 1 then 1 else 0) := by
  have heSquarefree := Squarefree.squarefree_of_dvd heP hP
  calc
    (∑ km ∈ e.divisorsAntidiagonal,
      (ArithmeticFunction.moebius km.1 : ℝ) *
        reciprocalSelbergTerm km.1 * reciprocalSelbergTerm km.2) =
        ∑ km ∈ e.divisorsAntidiagonal,
          (ArithmeticFunction.moebius km.1 : ℝ) * reciprocalSelbergTerm e := by
      apply sum_congr rfl
      intro km hkm
      have hprod := Nat.mem_divisorsAntidiagonal.mp hkm
      have hcoprime : km.1.Coprime km.2 := by
        apply Nat.coprime_of_squarefree_mul
        rw [hprod.1]
        exact heSquarefree
      rw [← hprod.1, reciprocalSelbergTerm_isMultiplicative.map_mul_of_coprime hcoprime]
      ring
    _ = reciprocalSelbergTerm e *
        ∑ km ∈ e.divisorsAntidiagonal,
          (ArithmeticFunction.moebius km.1 : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro km hkm
      ring
    _ = reciprocalSelbergTerm e *
        ∑ d ∈ e.divisors, (ArithmeticFunction.moebius d : ℝ) := by
      rw [Nat.sum_divisorsAntidiagonal fun d _ => (ArithmeticFunction.moebius d : ℝ)]
    _ = reciprocalSelbergTerm e * (if e = 1 then 1 else 0) := by
      rw [sum_divisors_moebius_real]

lemma convolution_sum_eq_one {P z l : ℕ} (hP : Squarefree P)
    (hl : l ∈ levelDivisors P z) :
    (∑ k ∈ coprimeLevelDivisors P z l,
      (ArithmeticFunction.moebius k : ℝ) * reciprocalSelbergTerm k *
        restrictedSelbergG P z (l * k)) = 1 := by
  have hlP : l ∣ P := (Nat.mem_divisors.mp (mem_filter.mp hl).1).1
  have hlPos : 0 < l := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero hlP)
  simp only [restrictedSelbergG, mul_sum]
  rw [convolution_double_sum_reindex hP hlP]
  apply Eq.trans (sum_congr rfl fun e he => sum_antidiagonal_moebius_term hP
    ((Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp he).1).1).1))
  have hone : 1 ∈ coprimeLevelDivisors P z l := by
    apply mem_filter.mpr
    constructor
    · exact one_mem_levelDivisors hP.ne_zero (lt_of_le_of_lt hlPos (mem_filter.mp hl).2)
    exact ⟨Nat.coprime_one_right l, by simpa using (mem_filter.mp hl).2⟩
  rw [sum_eq_single 1]
  · simp [reciprocalSelbergTerm_one]
  · intro e he hene
    simp [hene]
  · intro hnot
    exact (hnot hone).elim

lemma optimalWeight_innerSum {P z l : ℕ} (hP : Squarefree P) (hlP : l ∣ P) :
    (∑ d ∈ P.divisors,
      if l ∣ d then reciprocalNat d * optimalWeight P z d else 0) =
      if l ∈ levelDivisors P z then
        (ArithmeticFunction.moebius l : ℝ) * reciprocalSelbergTerm l / selbergG P z
      else 0 := by
  by_cases hl : l ∈ levelDivisors P z
  · rw [if_pos hl, ← sum_filter]
    have hsubset : (levelDivisors P z).filter (fun d => l ∣ d) ⊆
        P.divisors.filter fun d => l ∣ d := by
      intro d hd
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hd).1).1, (mem_filter.mp hd).2⟩
    calc
      (∑ d ∈ P.divisors.filter (fun d => l ∣ d),
          reciprocalNat d * optimalWeight P z d) =
          ∑ d ∈ (levelDivisors P z).filter (fun d => l ∣ d),
            reciprocalNat d * optimalWeight P z d := by
        symm
        apply sum_subset hsubset
        intro d hdBig hdSmall
        rw [optimalWeight, if_neg]
        · simp
        intro hdLevel
        exact hdSmall (mem_filter.mpr ⟨hdLevel, (mem_filter.mp hdBig).2⟩)
      _ = ∑ k ∈ coprimeLevelDivisors P z l,
          reciprocalNat (l * k) * optimalWeight P z (l * k) :=
        sum_levelDivisors_filter_dvd_eq hP hlP _
      _ = ∑ k ∈ coprimeLevelDivisors P z l,
          ((ArithmeticFunction.moebius l : ℝ) * reciprocalSelbergTerm l /
            selbergG P z) *
            ((ArithmeticFunction.moebius k : ℝ) * reciprocalSelbergTerm k *
              restrictedSelbergG P z (l * k)) := by
        apply sum_congr rfl
        intro k hk
        have hkData := mem_filter.mp hk
        have hkLevel := mem_filter.mp hkData.1
        have hlkP : l * k ∣ P := hkData.2.1.mul_dvd_of_dvd_of_dvd hlP
          (Nat.dvd_of_mem_divisors hkLevel.1)
        have hlkLevel : l * k ∈ levelDivisors P z := by
          exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hlkP, hP.ne_zero⟩, hkData.2.2⟩
        have hmu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hkData.2.1
        have hterm := reciprocalSelbergTerm_isMultiplicative.map_mul_of_coprime hkData.2.1
        rw [optimalWeight, if_pos hlkLevel]
        calc
          reciprocalNat (l * k) *
              ((ArithmeticFunction.moebius (l * k) : ℝ) *
                (reciprocalSelbergTerm (l * k) * (reciprocalNat (l * k))⁻¹) *
                  restrictedSelbergG P z (l * k) / selbergG P z) =
              (ArithmeticFunction.moebius (l * k) : ℝ) *
                (reciprocalNat (l * k) *
                  (reciprocalSelbergTerm (l * k) * (reciprocalNat (l * k))⁻¹)) *
                    restrictedSelbergG P z (l * k) / selbergG P z := by ring
          _ = _ := by
            rw [reciprocalNat_mul_divisorFactor hP hlkP, hmu, hterm]
            push_cast
            ring
      _ = ((ArithmeticFunction.moebius l : ℝ) * reciprocalSelbergTerm l /
          selbergG P z) *
          ∑ k ∈ coprimeLevelDivisors P z l,
            ((ArithmeticFunction.moebius k : ℝ) * reciprocalSelbergTerm k *
              restrictedSelbergG P z (l * k)) := by rw [mul_sum]
      _ = (ArithmeticFunction.moebius l : ℝ) * reciprocalSelbergTerm l /
          selbergG P z := by rw [convolution_sum_eq_one hP hl, mul_one]
  · rw [if_neg hl]
    apply sum_eq_zero
    intro d hd
    split_ifs with hld
    · rw [optimalWeight]
      split_ifs with hdLevel
      · exfalso
        apply hl
        have hdData := mem_filter.mp hdLevel
        have hdPos : 0 < d := Nat.pos_of_ne_zero
          (ne_zero_of_dvd_ne_zero hP.ne_zero (Nat.dvd_of_mem_divisors hdData.1))
        apply mem_filter.mpr
        exact ⟨Nat.mem_divisors.mpr ⟨hlP, hP.ne_zero⟩,
          (Nat.le_of_dvd hdPos hld).trans_lt hdData.2⟩
      · simp
    · rfl

lemma optimalWeight_mainSum (P k N z : ℕ) (hP : Squarefree P) (hz : 1 < z) :
    (intervalSieve P k N hP).mainSum
        (BoundingSieve.lambdaSquared (optimalWeight P z)) = (selbergG P z)⁻¹ := by
  let sieve := intervalSieve P k N hP
  rw [sieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  change (∑ l ∈ P.divisors, (reciprocalSelbergTerm l)⁻¹ *
      (∑ d ∈ P.divisors,
        if l ∣ d then reciprocalNat d * optimalWeight P z d else 0) ^ 2) =
    (selbergG P z)⁻¹
  have hG := selbergG_pos hP hz
  calc
    (∑ l ∈ P.divisors, (reciprocalSelbergTerm l)⁻¹ *
      (∑ d ∈ P.divisors,
        if l ∣ d then reciprocalNat d * optimalWeight P z d else 0) ^ 2) =
        ∑ l ∈ P.divisors,
          if l ∈ levelDivisors P z then reciprocalSelbergTerm l / (selbergG P z) ^ 2
          else 0 := by
      apply sum_congr rfl
      intro l hlPfin
      have hlP : l ∣ P := Nat.dvd_of_mem_divisors hlPfin
      rw [optimalWeight_innerSum hP hlP]
      split_ifs with hl
      · have hlSquarefree := Squarefree.squarefree_of_dvd hlP hP
        have hterm := reciprocalSelbergTerm_pos_of_dvd hP hlP
        have hmu : ((ArithmeticFunction.moebius l : ℝ) ^ 2) = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hlSquarefree
        rw [div_pow]
        field_simp
        nlinarith
      · simp
    _ = ∑ l ∈ levelDivisors P z, reciprocalSelbergTerm l / (selbergG P z) ^ 2 := by
      rw [← sum_filter]
      congr 1
      ext l
      simp [levelDivisors]
    _ = (selbergG P z)⁻¹ := by
      rw [← sum_div, show (∑ l ∈ levelDivisors P z, reciprocalSelbergTerm l) =
        selbergG P z by rfl]
      field_simp

def activeDivisors (P z d : ℕ) : Finset ℕ :=
  d.divisors.filter fun a => a ∈ levelDivisors P z

lemma activeDivisors_subset_divisors (P z d : ℕ) : activeDivisors P z d ⊆ d.divisors :=
  filter_subset _ _

lemma activeDivisors_card_le (P z d : ℕ) : (activeDivisors P z d).card ≤ z := by
  calc
    (activeDivisors P z d).card ≤ (range z).card := by
      apply card_le_card
      intro a ha
      exact mem_range.mpr (mem_filter.mp (mem_filter.mp ha).2).2
    _ = z := card_range z

lemma lambdaSquared_eq_active {P z d : ℕ} :
    BoundingSieve.lambdaSquared (optimalWeight P z) d =
      ∑ d₁ ∈ activeDivisors P z d, ∑ d₂ ∈ activeDivisors P z d,
        if d = d₁.lcm d₂ then optimalWeight P z d₁ * optimalWeight P z d₂ else 0 := by
  rw [BoundingSieve.lambdaSquared]
  calc
    (∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors,
      if d = d₁.lcm d₂ then optimalWeight P z d₁ * optimalWeight P z d₂ else 0) =
        ∑ d₁ ∈ activeDivisors P z d, ∑ d₂ ∈ d.divisors,
          if d = d₁.lcm d₂ then optimalWeight P z d₁ * optimalWeight P z d₂ else 0 := by
      symm
      apply sum_subset (activeDivisors_subset_divisors P z d)
      intro d₁ hd₁ hd₁Active
      have hd₁Not : d₁ ∉ levelDivisors P z := by
        intro hd₁Level
        exact hd₁Active (mem_filter.mpr ⟨hd₁, hd₁Level⟩)
      rw [optimalWeight, if_neg hd₁Not]
      simp
    _ = ∑ d₁ ∈ activeDivisors P z d, ∑ d₂ ∈ activeDivisors P z d,
        if d = d₁.lcm d₂ then optimalWeight P z d₁ * optimalWeight P z d₂ else 0 := by
      apply sum_congr rfl
      intro d₁ hd₁
      symm
      apply sum_subset (activeDivisors_subset_divisors P z d)
      intro d₂ hd₂ hd₂Active
      have hd₂Not : d₂ ∉ levelDivisors P z := by
        intro hd₂Level
        exact hd₂Active (mem_filter.mpr ⟨hd₂, hd₂Level⟩)
      have hweight₂ : optimalWeight P z d₂ = 0 := by simp [optimalWeight, hd₂Not]
      rw [hweight₂]
      simp

lemma abs_lambdaSquared_le {P z d : ℕ} (hP : Squarefree P) (hz : 1 < z) :
    |BoundingSieve.lambdaSquared (optimalWeight P z) d| ≤ (z : ℝ) ^ 2 := by
  rw [lambdaSquared_eq_active]
  calc
    |∑ d₁ ∈ activeDivisors P z d, ∑ d₂ ∈ activeDivisors P z d,
        if d = d₁.lcm d₂ then optimalWeight P z d₁ * optimalWeight P z d₂ else 0| ≤
        ∑ d₁ ∈ activeDivisors P z d, ∑ d₂ ∈ activeDivisors P z d,
          |if d = d₁.lcm d₂ then optimalWeight P z d₁ * optimalWeight P z d₂ else 0| := by
      calc
        |∑ d₁ ∈ activeDivisors P z d, ∑ d₂ ∈ activeDivisors P z d,
            if d = d₁.lcm d₂ then optimalWeight P z d₁ * optimalWeight P z d₂ else 0| ≤
            ∑ d₁ ∈ activeDivisors P z d,
              |∑ d₂ ∈ activeDivisors P z d,
                if d = d₁.lcm d₂ then optimalWeight P z d₁ * optimalWeight P z d₂ else 0| :=
          abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          apply sum_le_sum
          intro d₁ hd₁
          exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d₁ ∈ activeDivisors P z d, ∑ _d₂ ∈ activeDivisors P z d, (1 : ℝ) := by
      apply sum_le_sum
      intro d₁ hd₁
      apply sum_le_sum
      intro d₂ hd₂
      split_ifs
      · rw [abs_mul]
        exact mul_le_one₀ (abs_optimalWeight_le_one hP hz) (abs_nonneg _)
          (abs_optimalWeight_le_one hP hz)
      · simp
    _ = ((activeDivisors P z d).card : ℝ) ^ 2 := by
      simp [pow_two]
    _ ≤ (z : ℝ) ^ 2 := by
      gcongr
      exact_mod_cast activeDivisors_card_le P z d

lemma lambdaSquared_eq_zero_of_sq_le {P z d : ℕ} (hd : z ^ 2 ≤ d) :
    BoundingSieve.lambdaSquared (optimalWeight P z) d = 0 := by
  rw [lambdaSquared_eq_active]
  apply sum_eq_zero
  intro d₁ hd₁
  apply sum_eq_zero
  intro d₂ hd₂
  split_ifs with heq
  · exfalso
    have hd₁Lt : d₁ < z := (mem_filter.mp (mem_filter.mp hd₁).2).2
    have hd₂Lt : d₂ < z := (mem_filter.mp (mem_filter.mp hd₂).2).2
    have hd₁Pos : 0 < d₁ := Nat.pos_of_mem_divisors (mem_filter.mp hd₁).1
    have hd₂Pos : 0 < d₂ := Nat.pos_of_mem_divisors (mem_filter.mp hd₂).1
    have hlcmLe : d₁.lcm d₂ ≤ d₁ * d₂ := Nat.lcm_le_mul hd₁Pos hd₂Pos
    have hprod : d₁ * d₂ < z ^ 2 := by
      rw [pow_two]
      nlinarith
    rw [heq] at hd
    omega
  · rfl

lemma periodic_dvd (d : ℕ) : Function.Periodic (fun n : ℕ => d ∣ n) d := by
  intro n
  apply propext
  simp [add_comm]

lemma count_dvd_mul (d q : ℕ) (hd : 0 < d) :
    (d * q).count (fun n => d ∣ n) = q := by
  rw [Nat.count_eq_card_filter_range]
  let multiples := (range q).image fun j => d * j
  have heq : (range (d * q)).filter (fun n => d ∣ n) = multiples := by
    ext n
    simp only [mem_filter, mem_range, multiples, mem_image]
    constructor
    · rintro ⟨hnlt, ⟨j, rfl⟩⟩
      refine ⟨j, ?_, rfl⟩
      exact (Nat.mul_lt_mul_left hd).mp (by simpa [mul_comm] using hnlt)
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by exact (Nat.mul_lt_mul_left hd).mpr hj, dvd_mul_right _ _⟩
  rw [heq]
  have hinjective : Set.InjOn (fun j => d * j) (range q) := by
    intro a ha b hb hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
  simpa [multiples] using card_image_iff.mpr hinjective

lemma card_filter_dvd_full_period (k d q : ℕ) (hd : 0 < d) :
    ((Ico k (k + d * q)).filter fun n => d ∣ n).card = q := by
  rw [Nat.filter_Ico_card_eq_of_periodic k (d * q) (fun n => d ∣ n)]
  · exact count_dvd_mul d q hd
  simpa [mul_comm] using (periodic_dvd d).nat_mul q

lemma card_filter_dvd_short_le_one {k d r : ℕ} (hd : 0 < d) (hr : r < d) :
    ((Ico k (k + r)).filter fun n => d ∣ n).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_Ico] at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · obtain ⟨u, hu⟩ := ha.2
    obtain ⟨v, hv⟩ := hb.2
    subst a
    subst b
    have huv : u < v := (Nat.mul_lt_mul_left hd).mp hab
    have hgap : d ≤ d * v - d * u := by
      rw [← Nat.mul_sub_left_distrib]
      calc
        d = d * 1 := by simp
        _ ≤ d * (v - u) := Nat.mul_le_mul_left d (by omega)
    have hinterval : d * v - d * u < r := by omega
    omega
  · obtain ⟨u, hu⟩ := ha.2
    obtain ⟨v, hv⟩ := hb.2
    subst a
    subst b
    have hvu : v < u := (Nat.mul_lt_mul_left hd).mp hba
    have hgap : d ≤ d * u - d * v := by
      rw [← Nat.mul_sub_left_distrib]
      calc
        d = d * 1 := by simp
        _ ≤ d * (u - v) := Nat.mul_le_mul_left d (by omega)
    have hinterval : d * u - d * v < r := by omega
    omega

lemma card_filter_dvd_bounds (k N d : ℕ) (hd : 0 < d) :
    N / d ≤ ((Ico k (k + N)).filter fun n => d ∣ n).card ∧
      ((Ico k (k + N)).filter fun n => d ∣ n).card ≤ N / d + 1 := by
  let r := N % d
  let q := N / d
  have hN : r + d * q = N := Nat.mod_add_div N d
  have hr : r < d := Nat.mod_lt N hd
  let full := (Ico k (k + d * q)).filter fun n => d ∣ n
  let tail := (Ico (k + d * q) (k + d * q + r)).filter fun n => d ∣ n
  have hfull : full.card = q := card_filter_dvd_full_period k d q hd
  have htail : tail.card ≤ 1 := card_filter_dvd_short_le_one hd hr
  have hsplit : (Ico k (k + N)).filter (fun n => d ∣ n) = full ∪ tail := by
    rw [← hN]
    simp only [full, tail]
    rw [← filter_union]
    congr 1
    rw [Ico_union_Ico_eq_Ico (by omega) (by omega)]
    simp [add_comm, add_left_comm]
  have hdisjoint : Disjoint full tail := by
    rw [Finset.disjoint_left]
    intro n hnfull hntail
    simp only [full, tail, mem_filter, mem_Ico] at hnfull hntail
    omega
  rw [hsplit, card_union_of_disjoint hdisjoint, hfull]
  dsimp only [q]
  omega

lemma intervalSieve_rem_abs_le_one {P k N d : ℕ} {hP : Squarefree P}
    (hd : 0 < d) : |(intervalSieve P k N hP).rem d| ≤ 1 := by
  have hbounds := card_filter_dvd_bounds k N d hd
  let r := N % d
  let q := N / d
  have hN : r + d * q = N := Nat.mod_add_div N d
  have hr : r < d := Nat.mod_lt N hd
  have hdReal : (0 : ℝ) < d := by exact_mod_cast hd
  have hquot : (N : ℝ) / d = q + (r : ℝ) / d := by
    rw [← hN]
    push_cast
    field_simp
    ring
  have hrNonneg : (0 : ℝ) ≤ (r : ℝ) / d := by positivity
  have hrLt : (r : ℝ) / d < 1 := (div_lt_one hdReal).2 (by exact_mod_cast hr)
  simp only [BoundingSieve.rem, BoundingSieve.multSum, intervalSieve, reciprocalNat_of_pos hd,
    ]
  rw [sum_ite, sum_const, nsmul_eq_mul, mul_one, sum_const_zero, add_zero]
  have hcardLower : (q : ℝ) ≤ ((Ico k (k + N)).filter fun n => d ∣ n).card := by
    exact_mod_cast hbounds.1
  have hcardUpper : (((Ico k (k + N)).filter fun n => d ∣ n).card : ℝ) ≤ q + 1 := by
    exact_mod_cast hbounds.2
  rw [abs_le]
  constructor <;> rw [inv_mul_eq_div, hquot] <;> nlinarith

lemma optimalWeight_errSum_le (P k N z : ℕ) (hP : Squarefree P) (hz : 1 < z) :
    (intervalSieve P k N hP).errSum
        (BoundingSieve.lambdaSquared (optimalWeight P z)) ≤ (z : ℝ) ^ 4 := by
  let sieve := intervalSieve P k N hP
  rw [BoundingSieve.errSum]
  let activeOutputs := P.divisors.filter fun d => d < z ^ 2
  have hsubset : activeOutputs ⊆ P.divisors := filter_subset _ _
  calc
    (∑ d ∈ P.divisors,
      |BoundingSieve.lambdaSquared (optimalWeight P z) d| * |sieve.rem d|) =
        ∑ d ∈ activeOutputs,
          |BoundingSieve.lambdaSquared (optimalWeight P z) d| * |sieve.rem d| := by
      symm
      apply sum_subset hsubset
      intro d hdPfin hdActive
      have hdSq : z ^ 2 ≤ d := by
        by_contra hnot
        exact hdActive (mem_filter.mpr ⟨hdPfin, Nat.lt_of_not_ge hnot⟩)
      rw [lambdaSquared_eq_zero_of_sq_le hdSq]
      simp
    _ ≤ ∑ _d ∈ activeOutputs, ((z : ℝ) ^ 2) * 1 := by
      apply sum_le_sum
      intro d hd
      gcongr
      · exact abs_lambdaSquared_le hP hz
      · have hdP : d ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
        exact intervalSieve_rem_abs_le_one
          (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero hdP))
    _ = (activeOutputs.card : ℝ) * (z : ℝ) ^ 2 := by simp
    _ ≤ ((z ^ 2 : ℕ) : ℝ) * (z : ℝ) ^ 2 := by
      gcongr
      have hcard : activeOutputs.card ≤ (range (z ^ 2)).card := by
        apply card_le_card
        intro d hd
        exact mem_range.mpr (mem_filter.mp hd).2
      simpa using hcard
    _ = (z : ℝ) ^ 4 := by push_cast; ring

theorem card_filter_coprime_le_div_selbergG_add (P k N z : ℕ)
    (hP : Squarefree P) (hz : 1 < z) :
    (((Ico k (k + N)).filter fun n => P.Coprime n).card : ℝ) ≤
      (N : ℝ) / selbergG P z + (z : ℝ) ^ 4 := by
  let sieve := intervalSieve P k N hP
  have hupper := BoundingSieve.upperMoebius_lambdaSquared (optimalWeight P z)
    (optimalWeight_one hP hz)
  have hsieve := sieve.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared (optimalWeight P z)) hupper
  have hmain := optimalWeight_mainSum P k N z hP hz
  have herr := optimalWeight_errSum_le P k N z hP hz
  calc
    (((Ico k (k + N)).filter fun n => P.Coprime n).card : ℝ) = sieve.siftedSum := by
      simp [sieve, BoundingSieve.siftedSum, intervalSieve]
    _ ≤ sieve.totalMass * sieve.mainSum
          (BoundingSieve.lambdaSquared (optimalWeight P z)) +
        sieve.errSum (BoundingSieve.lambdaSquared (optimalWeight P z)) := hsieve
    _ ≤ (N : ℝ) * (selbergG P z)⁻¹ + (z : ℝ) ^ 4 := by
      rw [hmain]
      change (N : ℝ) * (selbergG P z)⁻¹ +
        sieve.errSum (BoundingSieve.lambdaSquared (optimalWeight P z)) ≤
          (N : ℝ) * (selbergG P z)⁻¹ + (z : ℝ) ^ 4
      exact add_le_add_right herr _
    _ = (N : ℝ) / selbergG P z + (z : ℝ) ^ 4 := by rw [div_eq_mul_inv]

theorem card_filter_coprime_le_three_mul_div_fullSelbergG {P k N T : ℕ}
    (hP : Squarefree P) (hT : 3 ≤ T)
    (hprime : ∀ p ∈ P.primeFactors, p ≤ T) (hpower : T ^ 101 ≤ N) :
    (((Ico k (k + N)).filter fun n => P.Coprime n).card : ℝ) ≤
      3 * (N : ℝ) / fullSelbergG P := by
  have hz : 1 < T ^ 25 := by
    have hTone : 1 < T := lt_of_lt_of_le (by norm_num) hT
    exact one_lt_pow₀ hTone (by norm_num)
  have hlevelPos := selbergG_pos hP hz
  have hfullPos := fullSelbergG_pos hP
  have hfullLevel := fullSelbergG_le_two_mul_level hP hT hprime
  have hfullCutoff := fullSelbergG_le_cutoff hP (by omega) hprime
  have hbase := card_filter_coprime_le_div_selbergG_add P k N (T ^ 25) hP hz
  have hmain : (N : ℝ) / selbergG P (T ^ 25) ≤
      (2 * (N : ℝ)) / fullSelbergG P := by
    rw [div_le_div_iff₀ hlevelPos hfullPos]
    nlinarith
  have hpowerReal : (T : ℝ) ^ 101 ≤ N := by exact_mod_cast hpower
  have herror : (((T ^ 25 : ℕ) : ℝ) ^ 4) ≤ (N : ℝ) / fullSelbergG P := by
    rw [le_div_iff₀ hfullPos]
    push_cast
    rw [← pow_mul]
    norm_num
    linarith [mul_le_mul_of_nonneg_left hfullCutoff
      (show (0 : ℝ) ≤ (T : ℝ) ^ 100 by positivity)]
  calc
    (((Ico k (k + N)).filter fun n => P.Coprime n).card : ℝ) ≤
        (N : ℝ) / selbergG P (T ^ 25) + (((T ^ 25 : ℕ) : ℝ) ^ 4) := hbase
    _ ≤ (2 * (N : ℝ)) / fullSelbergG P + (N : ℝ) / fullSelbergG P :=
      add_le_add hmain herror
    _ = 3 * (N : ℝ) / fullSelbergG P := by ring

theorem card_filter_coprime_le_two_mul_div_fullSelbergG_add {P k N T : ℕ}
    (hP : Squarefree P) (hT : 3 ≤ T)
    (hprime : ∀ p ∈ P.primeFactors, p ≤ T) :
    (((Ico k (k + N)).filter fun n => P.Coprime n).card : ℝ) ≤
      2 * (N : ℝ) / fullSelbergG P + (T : ℝ) ^ 100 := by
  have hz : 1 < T ^ 25 := by
    have hTone : 1 < T := lt_of_lt_of_le (by norm_num) hT
    exact one_lt_pow₀ hTone (by norm_num)
  have hlevelPos := selbergG_pos hP hz
  have hfullPos := fullSelbergG_pos hP
  have hfullLevel := fullSelbergG_le_two_mul_level hP hT hprime
  have hbase := card_filter_coprime_le_div_selbergG_add P k N (T ^ 25) hP hz
  have hmain : (N : ℝ) / selbergG P (T ^ 25) ≤
      (2 * (N : ℝ)) / fullSelbergG P := by
    rw [div_le_div_iff₀ hlevelPos hfullPos]
    nlinarith
  calc
    (((Ico k (k + N)).filter fun n => P.Coprime n).card : ℝ) ≤
        (N : ℝ) / selbergG P (T ^ 25) + (((T ^ 25 : ℕ) : ℝ) ^ 4) := hbase
    _ ≤ (2 * (N : ℝ)) / fullSelbergG P + (((T ^ 25 : ℕ) : ℝ) ^ 4) :=
      add_le_add hmain (le_refl _)
    _ = 2 * (N : ℝ) / fullSelbergG P + (T : ℝ) ^ 100 := by
      push_cast
      rw [← pow_mul]

def divisorWeight (H n : ℕ) : ℝ :=
  ∑ d ∈ H.divisors, if d ∣ n then reciprocalSelbergTerm d else 0

def divisorWeightAverageTerm : ArithmeticFunction ℝ :=
  reciprocalNat.pmul reciprocalSelbergTerm

def divisorWeightAverageFunction : ArithmeticFunction ℝ :=
  divisorWeightAverageTerm * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

def divisorWeightAverage (H : ℕ) : ℝ :=
  divisorWeightAverageFunction H

lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hpNotMem ih =>
      rw [Finset.prod_insert hpNotMem]
      have hpPrime : p.Prime := hs p (by simp)
      have hpNotDvd : ¬p ∣ ∏ q ∈ s, q := by
        rw [hpPrime.prime.dvd_finsetProd_iff]
        rintro ⟨q, hq, hpq⟩
        have hqp : q = p :=
          ((hs q (Finset.mem_insert_of_mem hq)).dvd_iff_eq hpPrime.ne_one).mp hpq
        exact hpNotMem (hqp ▸ hq)
      apply (Nat.squarefree_mul (hpPrime.coprime_iff_not_dvd.mpr hpNotDvd)).2
      exact ⟨hpPrime.squarefree,
        ih fun q hq => hs q (Finset.mem_insert_of_mem hq)⟩

lemma divisorWeightAverageTerm_isMultiplicative :
    divisorWeightAverageTerm.IsMultiplicative := by
  exact reciprocalNat_isMultiplicative.pmul reciprocalSelbergTerm_isMultiplicative

lemma divisorWeightAverageFunction_isMultiplicative :
    divisorWeightAverageFunction.IsMultiplicative := by
  exact divisorWeightAverageTerm_isMultiplicative.mul
    ArithmeticFunction.isMultiplicative_zeta.natCast

lemma divisorWeightAverage_eq_sum (H : ℕ) :
    divisorWeightAverage H =
      ∑ d ∈ H.divisors, reciprocalNat d * reciprocalSelbergTerm d := by
  rw [divisorWeightAverage, divisorWeightAverageFunction,
    ArithmeticFunction.coe_mul_zeta_apply]
  rfl

lemma reciprocalSelbergTerm_prime {p : ℕ} (hp : p.Prime) :
    reciprocalSelbergTerm p = 1 / (p - 1 : ℕ) := by
  have hfactor : fullSelbergG p = 1 + reciprocalSelbergTerm p := by
    rw [fullSelbergG, hp.divisors]
    rw [sum_insert (by simpa using Ne.symm hp.ne_one), sum_singleton,
      reciprocalSelbergTerm_one]
  rw [fullSelbergG_prime hp] at hfactor
  have hpPred : (0 : ℝ) < (p - 1 : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
  have hpSplit : (p : ℝ) = (p - 1 : ℕ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hp.one_le).symm
  rw [one_div]
  field_simp [hpPred.ne'] at hfactor ⊢
  rw [hpSplit] at hfactor
  nlinarith

lemma divisorWeightAverage_prime {p : ℕ} (hp : p.Prime) :
    divisorWeightAverage p = 1 + 1 / ((p : ℝ) * (p - 1 : ℕ)) := by
  rw [divisorWeightAverage_eq_sum, hp.divisors]
  rw [sum_insert (by simpa using Ne.symm hp.ne_one), sum_singleton,
    reciprocalSelbergTerm_one, reciprocalNat_of_pos hp.pos,
    reciprocalSelbergTerm_prime hp]
  rw [reciprocalNat_one]
  ring

lemma divisorWeightAverage_eq_prod {H : ℕ} (hH : Squarefree H) :
    divisorWeightAverage H =
      ∏ p ∈ H.primeFactors, (1 + 1 / ((p : ℝ) * (p - 1 : ℕ))) := by
  change divisorWeightAverageFunction H = _
  rw [← divisorWeightAverageFunction_isMultiplicative.prod_primeFactors hH]
  apply Finset.prod_congr rfl
  intro p hp
  exact divisorWeightAverage_prime (Nat.prime_of_mem_primeFactors hp)

lemma sum_Icc_inv_mul_pred {M : ℕ} (hM : 1 ≤ M) :
    (∑ n ∈ Icc 2 M, (1 : ℝ) / ((n : ℝ) * (n - 1 : ℕ))) = 1 - 1 / M := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
      rw [sum_Icc_succ_top (by omega), ih]
      have hMPos : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_lt_one.trans_le hM)
      have hMSuccPos : (0 : ℝ) < M + 1 := by positivity
      push_cast
      field_simp [hMPos.ne', hMSuccPos.ne']
      ring

lemma sum_inv_mul_pred_le_one {s : Finset ℕ} (hs : ∀ n ∈ s, 2 ≤ n) :
    (∑ n ∈ s, (1 : ℝ) / ((n : ℝ) * (n - 1 : ℕ))) ≤ 1 := by
  by_cases hsEmpty : s = ∅
  · simp [hsEmpty]
  let M := s.max' (Finset.nonempty_iff_ne_empty.mpr hsEmpty)
  have hM : 1 ≤ M :=
    Nat.one_le_iff_ne_zero.mpr (by
      have := hs M (Finset.max'_mem s (Finset.nonempty_iff_ne_empty.mpr hsEmpty))
      omega)
  have hsubset : s ⊆ Icc 2 M := by
    intro n hn
    exact mem_Icc.mpr ⟨hs n hn, Finset.le_max' s n hn⟩
  calc
    (∑ n ∈ s, (1 : ℝ) / ((n : ℝ) * (n - 1 : ℕ))) ≤
        ∑ n ∈ Icc 2 M, (1 : ℝ) / ((n : ℝ) * (n - 1 : ℕ)) := by
      apply sum_le_sum_of_subset_of_nonneg hsubset
      intro n hn hnNot
      positivity
    _ = 1 - 1 / M := sum_Icc_inv_mul_pred hM
    _ ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / M := by positivity
      linarith

lemma divisorWeightAverage_le_three {H : ℕ} (hH : Squarefree H) :
    divisorWeightAverage H ≤ 3 := by
  rw [divisorWeightAverage_eq_prod hH]
  calc
    (∏ p ∈ H.primeFactors, (1 + 1 / ((p : ℝ) * (p - 1 : ℕ)))) ≤
        Real.exp (∑ p ∈ H.primeFactors,
          (1 : ℝ) / ((p : ℝ) * (p - 1 : ℕ))) := by
      exact Real.prod_one_add_le_exp_sum _ fun p => by positivity
    _ ≤ Real.exp 1 := by
      rw [Real.exp_le_exp]
      exact sum_inv_mul_pred_le_one fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le

lemma prod_div_pred_le_three_mul_prod_one_add_inv {s : Finset ℕ}
    (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, (p : ℝ) / (p - 1 : ℕ)) ≤
      3 * ∏ p ∈ s, (1 + 1 / (p : ℝ)) := by
  have hfactor (p : ℕ) (hp : 2 ≤ p) :
      (p : ℝ) / (p - 1 : ℕ) =
        (1 + 1 / (p : ℝ)) * (1 + 1 / ((p : ℝ) ^ 2 - 1)) := by
    have hpPos : (0 : ℝ) < p := by exact_mod_cast (Nat.zero_lt_of_lt hp)
    have hpPred : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast (by omega : 0 < p - 1)
    have hpReal : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hpSq : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have hpSub : (p : ℝ) - 1 ≠ 0 := by nlinarith
    rw [Nat.cast_sub (by omega : 1 ≤ p)]
    field_simp [hpPos.ne', hpSub, hpSq]
    ring
  have hresidual :
      (∏ p ∈ s, (1 + 1 / ((p : ℝ) ^ 2 - 1))) ≤ 3 := by
    calc
      (∏ p ∈ s, (1 + 1 / ((p : ℝ) ^ 2 - 1))) ≤
          Real.exp (∑ p ∈ s, (1 : ℝ) / ((p : ℝ) ^ 2 - 1)) := by
        calc
          (∏ p ∈ s, (1 + 1 / ((p : ℝ) ^ 2 - 1))) ≤
              ∏ p ∈ s, Real.exp (1 / ((p : ℝ) ^ 2 - 1)) := by
            apply Finset.prod_le_prod₀
            · intro p hp
              have hpReal : (2 : ℝ) ≤ p := by exact_mod_cast hs p hp
              have : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
              positivity
            · intro p hp
              calc
                1 + 1 / ((p : ℝ) ^ 2 - 1) =
                    1 / ((p : ℝ) ^ 2 - 1) + 1 := by ring
                _ ≤ Real.exp (1 / ((p : ℝ) ^ 2 - 1)) :=
                  Real.add_one_le_exp _
          _ = Real.exp (∑ p ∈ s, (1 : ℝ) / ((p : ℝ) ^ 2 - 1)) := by
            rw [Real.exp_sum]
      _ ≤ Real.exp (∑ p ∈ s, (1 : ℝ) / ((p : ℝ) * (p - 1 : ℕ))) := by
        rw [Real.exp_le_exp]
        apply sum_le_sum
        intro p hp
        have hpTwo := hs p hp
        have hpPos : (0 : ℝ) < p := by exact_mod_cast (Nat.zero_lt_of_lt hpTwo)
        have hpPred : (0 : ℝ) < (p - 1 : ℕ) := by
          exact_mod_cast (by omega : 0 < p - 1)
        have hpReal : (2 : ℝ) ≤ p := by exact_mod_cast hpTwo
        apply one_div_le_one_div_of_le (mul_pos hpPos hpPred)
        rw [Nat.cast_sub (by omega : 1 ≤ p)]
        norm_num
        calc
          (p : ℝ) * ((p : ℝ) - 1) = (p : ℝ) ^ 2 - p := by ring
          _ ≤ (p : ℝ) ^ 2 - 1 := sub_le_sub_left (by nlinarith) _
      _ ≤ Real.exp 1 := by
        rw [Real.exp_le_exp]
        exact sum_inv_mul_pred_le_one hs
      _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  calc
    (∏ p ∈ s, (p : ℝ) / (p - 1 : ℕ)) =
        (∏ p ∈ s, (1 + 1 / (p : ℝ))) *
          ∏ p ∈ s, (1 + 1 / ((p : ℝ) ^ 2 - 1)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      exact hfactor p (hs p hp)
    _ ≤ (∏ p ∈ s, (1 + 1 / (p : ℝ))) * 3 := by
      exact mul_le_mul_of_nonneg_left hresidual (by positivity)
    _ = 3 * ∏ p ∈ s, (1 + 1 / (p : ℝ)) := by ring

lemma divisorWeight_nonneg {H n : ℕ} (hH : Squarefree H) :
    0 ≤ divisorWeight H n := by
  apply sum_nonneg
  intro d hd
  split_ifs
  · exact (reciprocalSelbergTerm_pos_of_dvd hH
      (Nat.dvd_of_mem_divisors hd)).le
  · rfl

def weightedIntervalSieve (P H N : ℕ) (hP : Squarefree P) (hH : Squarefree H) :
    BoundingSieve where
  support := Ico 1 (1 + N)
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := divisorWeight H
  weights_nonneg := fun n => divisorWeight_nonneg hH
  totalMass := N * divisorWeightAverage H
  nu := reciprocalNat
  nu_mult := reciprocalNat_isMultiplicative
  nu_pos_of_prime := by
    intro p hp hpdvd
    rw [reciprocalNat_of_pos hp.pos]
    exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hpdvd
    rw [reciprocalNat_of_pos hp.pos]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

lemma weightedIntervalSieve_selbergTerms (P H N : ℕ)
    (hP : Squarefree P) (hH : Squarefree H) :
    (weightedIntervalSieve P H N hP hH).selbergTerms = reciprocalSelbergTerm := rfl

lemma weighted_multSum_eq {P H N e : ℕ} (hP : Squarefree P) (hH : Squarefree H)
    (heH : e.Coprime H) :
    (weightedIntervalSieve P H N hP hH).multSum e =
      ∑ a ∈ H.divisors, reciprocalSelbergTerm a *
        (((Ico 1 (1 + N)).filter fun n => e * a ∣ n).card : ℝ) := by
  simp only [BoundingSieve.multSum, weightedIntervalSieve, divisorWeight]
  calc
    (∑ n ∈ Ico 1 (1 + N),
        if e ∣ n then ∑ a ∈ H.divisors, if a ∣ n then reciprocalSelbergTerm a else 0
        else 0) =
        ∑ n ∈ Ico 1 (1 + N), ∑ a ∈ H.divisors,
          if e * a ∣ n then reciprocalSelbergTerm a else 0 := by
      apply sum_congr rfl
      intro n hn
      by_cases he : e ∣ n
      · rw [if_pos he]
        apply sum_congr rfl
        intro a ha
        have hea : e.Coprime a := heH.of_dvd_right (Nat.dvd_of_mem_divisors ha)
        by_cases han : a ∣ n
        · rw [if_pos han, if_pos (hea.mul_dvd_of_dvd_of_dvd he han)]
        · rw [if_neg han, if_neg]
          intro hean
          exact han (dvd_of_mul_left_dvd hean)
      · rw [if_neg he]
        symm
        apply sum_eq_zero
        intro a ha
        rw [if_neg]
        intro hean
        exact he (dvd_of_mul_right_dvd hean)
    _ = ∑ a ∈ H.divisors, ∑ n ∈ Ico 1 (1 + N),
        if e * a ∣ n then reciprocalSelbergTerm a else 0 := by
      rw [sum_comm]
    _ = ∑ a ∈ H.divisors, reciprocalSelbergTerm a *
        (((Ico 1 (1 + N)).filter fun n => e * a ∣ n).card : ℝ) := by
      apply sum_congr rfl
      intro a ha
      rw [← sum_filter]
      simp [mul_comm]

lemma weightedIntervalSieve_rem_abs_le_full {P H N e : ℕ}
    (hP : Squarefree P) (hH : Squarefree H) (he : 0 < e) (heH : e.Coprime H) :
    |(weightedIntervalSieve P H N hP hH).rem e| ≤ fullSelbergG H := by
  have htermNonneg : ∀ a ∈ H.divisors, 0 ≤ reciprocalSelbergTerm a := by
    intro a ha
    exact (reciprocalSelbergTerm_pos_of_dvd hH
      (Nat.dvd_of_mem_divisors ha)).le
  have hcard (a : ℕ) (ha : a ∈ H.divisors) :
      |((((Ico 1 (1 + N)).filter fun n => e * a ∣ n).card : ℝ) -
          (N : ℝ) / (e * a : ℕ))| ≤ 1 := by
    have haPos : 0 < a := Nat.pos_of_mem_divisors ha
    have heaPos : 0 < e * a := Nat.mul_pos he haPos
    simpa [BoundingSieve.rem, BoundingSieve.multSum, intervalSieve,
      reciprocalNat_of_pos heaPos, div_eq_mul_inv, mul_comm] using
      (intervalSieve_rem_abs_le_one (P := 1) (k := 1) (N := N)
        (d := e * a) (hP := by simp) heaPos)
  rw [BoundingSieve.rem, weighted_multSum_eq hP hH heH]
  change |(∑ a ∈ H.divisors, reciprocalSelbergTerm a *
      (((Ico 1 (1 + N)).filter fun n => e * a ∣ n).card : ℝ)) -
      reciprocalNat e * ((N : ℝ) * divisorWeightAverage H)| ≤ _
  rw [divisorWeightAverage_eq_sum, reciprocalNat_of_pos he]
  change |(∑ a ∈ H.divisors, reciprocalSelbergTerm a *
      (((Ico 1 (1 + N)).filter fun n => e * a ∣ n).card : ℝ)) -
      (e : ℝ)⁻¹ * ((N : ℝ) *
        ∑ a ∈ H.divisors, reciprocalNat a * reciprocalSelbergTerm a)| ≤ _
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  calc
    |∑ a ∈ H.divisors,
        (reciprocalSelbergTerm a *
            (((Ico 1 (1 + N)).filter fun n => e * a ∣ n).card : ℝ) -
          (e : ℝ)⁻¹ * ((N : ℝ) *
            (reciprocalNat a * reciprocalSelbergTerm a)))| ≤
        ∑ a ∈ H.divisors,
          |reciprocalSelbergTerm a *
              (((Ico 1 (1 + N)).filter fun n => e * a ∣ n).card : ℝ) -
            (e : ℝ)⁻¹ * ((N : ℝ) *
              (reciprocalNat a * reciprocalSelbergTerm a))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ H.divisors, reciprocalSelbergTerm a := by
      apply sum_le_sum
      intro a ha
      have haPos : 0 < a := Nat.pos_of_mem_divisors ha
      rw [reciprocalNat_of_pos haPos]
      have hrearrange :
          reciprocalSelbergTerm a *
                (((Ico 1 (1 + N)).filter fun n => e * a ∣ n).card : ℝ) -
              (e : ℝ)⁻¹ * ((N : ℝ) *
                ((a : ℝ)⁻¹ * reciprocalSelbergTerm a)) =
            reciprocalSelbergTerm a *
              (((((Ico 1 (1 + N)).filter fun n => e * a ∣ n).card : ℝ)) -
                (N : ℝ) / (e * a : ℕ)) := by
        push_cast
        field_simp
      rw [hrearrange, abs_mul, abs_of_nonneg (htermNonneg a ha)]
      exact mul_le_of_le_one_right (htermNonneg a ha) (hcard a ha)
    _ = fullSelbergG H := rfl

lemma weighted_optimalWeight_mainSum (P H N z : ℕ)
    (hP : Squarefree P) (hH : Squarefree H) (hz : 1 < z) :
    (weightedIntervalSieve P H N hP hH).mainSum
        (BoundingSieve.lambdaSquared (optimalWeight P z)) = (selbergG P z)⁻¹ := by
  simpa [BoundingSieve.mainSum, weightedIntervalSieve, intervalSieve] using
    optimalWeight_mainSum P 0 0 z hP hz

lemma weighted_optimalWeight_errSum_le {P H N T : ℕ}
    (hP : Squarefree P) (hH : Squarefree H) (hPH : P.Coprime H)
    (hT : 3 ≤ T) (hHprime : ∀ p ∈ H.primeFactors, p ≤ T) :
    (weightedIntervalSieve P H N hP hH).errSum
        (BoundingSieve.lambdaSquared (optimalWeight P (T ^ 25))) ≤ (T : ℝ) ^ 101 := by
  let sieve := weightedIntervalSieve P H N hP hH
  have hz : 1 < T ^ 25 := by
    exact one_lt_pow₀ (lt_of_lt_of_le (by norm_num) hT) (by norm_num)
  have hHfull : fullSelbergG H ≤ T := fullSelbergG_le_cutoff hH
    (by omega) hHprime
  rw [BoundingSieve.errSum]
  let activeOutputs := P.divisors.filter fun d => d < (T ^ 25) ^ 2
  have hsubset : activeOutputs ⊆ P.divisors := filter_subset _ _
  calc
    (∑ d ∈ P.divisors,
      |BoundingSieve.lambdaSquared (optimalWeight P (T ^ 25)) d| * |sieve.rem d|) =
        ∑ d ∈ activeOutputs,
          |BoundingSieve.lambdaSquared (optimalWeight P (T ^ 25)) d| *
            |sieve.rem d| := by
      symm
      apply sum_subset hsubset
      intro d hdPfin hdActive
      have hdSq : (T ^ 25) ^ 2 ≤ d := by
        by_contra hnot
        exact hdActive (mem_filter.mpr ⟨hdPfin, Nat.lt_of_not_ge hnot⟩)
      rw [lambdaSquared_eq_zero_of_sq_le hdSq]
      simp
    _ ≤ ∑ _d ∈ activeOutputs, (((T ^ 25 : ℕ) : ℝ) ^ 2) * (T : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hdP : d ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
      have hdPos : 0 < d :=
        Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero hdP)
      have hdH : d.Coprime H := hPH.of_dvd_left hdP
      exact mul_le_mul (abs_lambdaSquared_le hP hz)
        ((weightedIntervalSieve_rem_abs_le_full hP hH hdPos hdH).trans hHfull)
        (abs_nonneg _) (by positivity)
    _ = (activeOutputs.card : ℝ) * (((T ^ 25 : ℕ) : ℝ) ^ 2 * (T : ℝ)) := by
      simp
    _ ≤ ((((T ^ 25) ^ 2 : ℕ) : ℝ)) *
        (((T ^ 25 : ℕ) : ℝ) ^ 2 * (T : ℝ)) := by
      gcongr
      have hcard : activeOutputs.card ≤ (range ((T ^ 25) ^ 2)).card := by
        apply card_le_card
        intro d hd
        exact mem_range.mpr (mem_filter.mp hd).2
      simpa using hcard
    _ = (T : ℝ) ^ 101 := by
      push_cast
      ring

theorem weighted_coprime_sum_le_seven_mul_div_fullSelbergG
    {P H N T : ℕ} (hP : Squarefree P) (hH : Squarefree H) (hPH : P.Coprime H)
    (hT : 3 ≤ T) (hPprime : ∀ p ∈ P.primeFactors, p ≤ T)
    (hHprime : ∀ p ∈ H.primeFactors, p ≤ T) (hpower : T ^ 102 ≤ N) :
    (∑ n ∈ Ico 1 (1 + N), if P.Coprime n then divisorWeight H n else 0) ≤
      7 * (N : ℝ) / fullSelbergG P := by
  let sieve := weightedIntervalSieve P H N hP hH
  have hz : 1 < T ^ 25 := by
    exact one_lt_pow₀ (lt_of_lt_of_le (by norm_num) hT) (by norm_num)
  have hGpos := selbergG_pos hP hz
  have hfullPos := fullSelbergG_pos hP
  have hfullLevel := fullSelbergG_le_two_mul_level hP hT hPprime
  have hfullCutoff := fullSelbergG_le_cutoff hP
    (by omega) hPprime
  have hmain := weighted_optimalWeight_mainSum P H N (T ^ 25) hP hH hz
  have herr := weighted_optimalWeight_errSum_le (N := N) hP hH hPH hT hHprime
  have hupper := BoundingSieve.upperMoebius_lambdaSquared (optimalWeight P (T ^ 25))
    (optimalWeight_one hP hz)
  have hsieve := sieve.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared (optimalWeight P (T ^ 25))) hupper
  have havg := divisorWeightAverage_le_three hH
  have hmainBound :
      (N : ℝ) * divisorWeightAverage H * (selbergG P (T ^ 25))⁻¹ ≤
        6 * (N : ℝ) / fullSelbergG P := by
    rw [div_eq_mul_inv]
    have hN : (0 : ℝ) ≤ N := by positivity
    have hlevelInv : (selbergG P (T ^ 25))⁻¹ ≤
        2 * (fullSelbergG P)⁻¹ := by
      rw [← one_div, ← div_eq_mul_inv]
      rw [div_le_div_iff₀ hGpos hfullPos]
      linarith
    calc
      (N : ℝ) * divisorWeightAverage H * (selbergG P (T ^ 25))⁻¹ ≤
          (N : ℝ) * 3 * (2 * (fullSelbergG P)⁻¹) := by gcongr
      _ = 6 * (N : ℝ) * (fullSelbergG P)⁻¹ := by ring
  have herrorBound : (T : ℝ) ^ 101 ≤ (N : ℝ) / fullSelbergG P := by
    rw [le_div_iff₀ hfullPos]
    have hpowerReal : (T : ℝ) ^ 102 ≤ N := by exact_mod_cast hpower
    calc
      (T : ℝ) ^ 101 * fullSelbergG P ≤ (T : ℝ) ^ 101 * T := by
        gcongr
      _ = (T : ℝ) ^ 102 := by ring
      _ ≤ N := hpowerReal
  calc
    (∑ n ∈ Ico 1 (1 + N), if P.Coprime n then divisorWeight H n else 0) =
        sieve.siftedSum := by
      simp [sieve, BoundingSieve.siftedSum, weightedIntervalSieve]
    _ ≤ sieve.totalMass * sieve.mainSum
          (BoundingSieve.lambdaSquared (optimalWeight P (T ^ 25))) +
        sieve.errSum (BoundingSieve.lambdaSquared (optimalWeight P (T ^ 25))) := hsieve
    _ ≤ (N : ℝ) * divisorWeightAverage H * (selbergG P (T ^ 25))⁻¹ +
        (T : ℝ) ^ 101 := by
      change (N : ℝ) * divisorWeightAverage H *
          sieve.mainSum (BoundingSieve.lambdaSquared (optimalWeight P (T ^ 25))) +
        sieve.errSum (BoundingSieve.lambdaSquared (optimalWeight P (T ^ 25))) ≤ _
      rw [hmain]
      exact add_le_add le_rfl herr
    _ ≤ 6 * (N : ℝ) / fullSelbergG P + (N : ℝ) / fullSelbergG P :=
      add_le_add hmainBound herrorBound
    _ = 7 * (N : ℝ) / fullSelbergG P := by ring

lemma divisorWeight_eq_fullSelbergG_gcd {H n : ℕ} (hH : Squarefree H) :
    divisorWeight H n = fullSelbergG (H.gcd n) := by
  rw [divisorWeight, fullSelbergG]
  rw [← sum_filter]
  congr 1
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdH, hH0⟩, hdn⟩
    exact ⟨dvd_gcd hdH hdn, Nat.gcd_ne_zero_left hH0⟩
  · rintro ⟨hdgcd, hgcd0⟩
    exact ⟨⟨hdgcd.trans (Nat.gcd_dvd_left H n), hH.ne_zero⟩,
      hdgcd.trans (Nat.gcd_dvd_right H n)⟩

lemma divisorWeight_eq_prod {H n : ℕ} (hH : Squarefree H) (hn : n ≠ 0) :
    divisorWeight H n =
      ∏ p ∈ H.primeFactors.filter (fun p => p ∣ n),
        (p : ℝ) / (p - 1 : ℕ) := by
  have hgcdSquarefree : Squarefree (H.gcd n) :=
    Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left H n) hH
  rw [divisorWeight_eq_fullSelbergG_gcd hH,
    fullSelbergG_eq_prod_primeFactors hgcdSquarefree]
  have hprimeFactors : (H.gcd n).primeFactors =
      H.primeFactors.filter (fun p => p ∣ n) := by
    rw [Nat.primeFactors_gcd hH.ne_zero hn]
    ext p
    simp only [mem_inter, mem_filter]
    constructor
    · rintro ⟨hpH, hpn⟩
      exact ⟨hpH, Nat.dvd_of_mem_primeFactors hpn⟩
    · rintro ⟨hpH, hpn⟩
      exact ⟨hpH, Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hpH, hpn, hn⟩⟩
  rw [hprimeFactors]
  apply prod_congr rfl
  intro p hp
  exact fullSelbergG_prime
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)

lemma card_filter_dvd_Ico_one (d N : ℕ) :
    ((Ico 1 (1 + N)).filter fun n => d ∣ n).card = N / d := by
  have hcard := Nat.card_multiples N d
  let shift : ℕ → ℕ := fun n => n + 1
  let source := (range N).filter fun n => d ∣ n + 1
  have heq : ((Ico 1 (1 + N)).filter fun n => d ∣ n) = source.image shift := by
    ext n
    constructor
    · intro hn
      obtain ⟨hnIco, hdn⟩ := mem_filter.mp hn
      have hnBounds := mem_Ico.mp hnIco
      refine mem_image.mpr ⟨n - 1, ?_, ?_⟩
      · apply mem_filter.mpr
        exact ⟨mem_range.mpr (by omega), by
          simpa [Nat.sub_add_cancel hnBounds.1] using hdn⟩
      · simp [shift, Nat.sub_add_cancel hnBounds.1]
    · intro hn
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
      obtain ⟨hmRange, hdm⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by simp [shift], by
        have := mem_range.mp hmRange
        simp only [shift]
        omega⟩, by simpa [shift] using hdm⟩
  rw [heq, card_image_iff.mpr (Set.injOn_of_injective fun _ _ h => by
    simp only [shift] at h
    omega)]
  exact hcard

lemma sum_divisorWeight_le_three_mul (H N : ℕ) (hH : Squarefree H) :
    (∑ n ∈ Ico 1 (1 + N), divisorWeight H n) ≤ 3 * N := by
  calc
    (∑ n ∈ Ico 1 (1 + N), divisorWeight H n) =
        ∑ d ∈ H.divisors, reciprocalSelbergTerm d * (N / d : ℕ) := by
      simp only [divisorWeight]
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter]
      simp [card_filter_dvd_Ico_one, mul_comm]
    _ ≤ (N : ℝ) * divisorWeightAverage H := by
      rw [divisorWeightAverage_eq_sum, mul_sum]
      apply sum_le_sum
      intro d hd
      have hdPos : 0 < d := Nat.pos_of_mem_divisors hd
      have hterm := (reciprocalSelbergTerm_pos_of_dvd hH
        (Nat.dvd_of_mem_divisors hd)).le
      rw [reciprocalNat_of_pos hdPos]
      have hfloor : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
      calc
        reciprocalSelbergTerm d * ((N / d : ℕ) : ℝ) ≤
            reciprocalSelbergTerm d * ((N : ℝ) / d) :=
          mul_le_mul_of_nonneg_left hfloor hterm
        _ = (N : ℝ) * ((d : ℝ)⁻¹ * reciprocalSelbergTerm d) := by ring
    _ ≤ (N : ℝ) * 3 := by
      gcongr
      exact divisorWeightAverage_le_three hH
    _ = 3 * N := by ring

def sieveRoot (N : ℕ) : ℕ :=
  Nat.findGreatest (fun T => T ^ 102 ≤ N) N

lemma sieveRoot_pow_le (N : ℕ) : sieveRoot N ^ 102 ≤ N := by
  unfold sieveRoot
  exact Nat.findGreatest_spec (P := fun T => T ^ 102 ≤ N) (Nat.zero_le N) (by norm_num)

lemma sieveRoot_pos {N : ℕ} (hN : 0 < N) : 0 < sieveRoot N := by
  apply Nat.zero_lt_of_lt
  apply Nat.le_findGreatest (m := 1)
  · omega
  · simpa only [one_pow] using (show 1 ≤ N by omega)

lemma lt_sieveRoot_succ_pow {N : ℕ} (_hN : 0 < N) :
    N < (sieveRoot N + 1) ^ 102 := by
  by_contra hnot
  have hpower : (sieveRoot N + 1) ^ 102 ≤ N := Nat.le_of_not_gt hnot
  have hbasePower : sieveRoot N + 1 ≤ (sieveRoot N + 1) ^ 102 := by
    exact le_self_pow (by omega) (by norm_num)
  have hbaseN : sieveRoot N + 1 ≤ N := hbasePower.trans hpower
  exact (Nat.findGreatest_is_greatest (show sieveRoot N < sieveRoot N + 1 by omega)
    hbaseN) hpower

lemma lt_sieveRoot_pow_204 {N : ℕ} (hroot : 2 ≤ sieveRoot N) :
    N < sieveRoot N ^ 204 := by
  have hrootN : sieveRoot N ≤ N := Nat.findGreatest_le N
  have hN : 0 < N := by omega
  calc
    N < (sieveRoot N + 1) ^ 102 := lt_sieveRoot_succ_pow hN
    _ ≤ (sieveRoot N ^ 2) ^ 102 := by
      exact Nat.pow_le_pow_left (by nlinarith) 102
    _ = sieveRoot N ^ 204 := by rw [← pow_mul]

lemma large_base_le_sieveRoot {N : ℕ}
    (hlarge : (10 ^ 2000 + 1) ^ 102 ≤ N) :
    10 ^ 2000 + 1 ≤ sieveRoot N := by
  apply Nat.le_findGreatest
  · exact (le_self_pow (by norm_num : 1 ≤ 10 ^ 2000 + 1) (by norm_num)).trans hlarge
  · exact hlarge

lemma primeReciprocal_sum_le_twenty_four {s : Finset ℕ} {T : ℕ}
    (hTlarge : 10 ^ 2000 < T)
    (hs : ∀ p ∈ s, p.Prime ∧ T ≤ p ∧ p ≤ T ^ 2500) :
    (∑ p ∈ s, 1 / (p : ℝ)) ≤ 24 := by
  let low := s.filter fun p => p ≤ T ^ 50
  let high := s.filter fun p => T ^ 50 < p
  have hsplit : s = low ∪ high := by
    ext p
    by_cases hp : p ≤ T ^ 50
    · simp [low, high, hp]
    · have hp' : T ^ 50 < p := Nat.lt_of_not_ge hp
      simp [low, high, hp, hp']
  have hdisjoint : Disjoint low high := by
    rw [Finset.disjoint_left]
    intro p hpLow hpHigh
    simp [low, high] at hpLow hpHigh
    omega
  rw [hsplit, sum_union hdisjoint]
  have hlow : (∑ p ∈ low, 1 / (p : ℝ)) ≤ 12 := by
    calc
      (∑ p ∈ low, 1 / (p : ℝ)) ≤
          ∑ p ∈ (Icc T (T ^ 50)).filter Nat.Prime, 1 / (p : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          have hpData := hs p (mem_filter.mp hp).1
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpData.2.1, (mem_filter.mp hp).2⟩,
            hpData.1⟩
        · intro p hp hpNot
          positivity
      _ = PrimeReciprocal.intervalSum T (T ^ 50) := rfl
      _ ≤ 12 := PrimeReciprocal.intervalSum_pow_fifty_le T hTlarge
  have hT50large : 10 ^ 2000 < T ^ 50 := by
    have hTpos : 0 < T := (by positivity : 0 < 10 ^ 2000).trans hTlarge
    calc
      10 ^ 2000 < T := hTlarge
      _ ≤ T ^ 50 := le_self_pow hTpos (by norm_num)
  have hhigh : (∑ p ∈ high, 1 / (p : ℝ)) ≤ 12 := by
    calc
      (∑ p ∈ high, 1 / (p : ℝ)) ≤
          ∑ p ∈ (Icc (T ^ 50) ((T ^ 50) ^ 50)).filter Nat.Prime,
            1 / (p : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          have hpData := hs p (mem_filter.mp hp).1
          have hpHigh := (mem_filter.mp hp).2
          apply mem_filter.mpr
          refine ⟨mem_Icc.mpr ⟨hpHigh.le, ?_⟩, hpData.1⟩
          rw [← pow_mul]
          norm_num
          exact hpData.2.2
        · intro p hp hpNot
          positivity
      _ = PrimeReciprocal.intervalSum (T ^ 50) ((T ^ 50) ^ 50) := rfl
      _ ≤ 12 := PrimeReciprocal.intervalSum_pow_fifty_le (T ^ 50) hT50large
  linarith

lemma primeFactorProduct_le_exp_48 {s : Finset ℕ} {T : ℕ}
    (hTlarge : 10 ^ 2000 < T)
    (hs : ∀ p ∈ s, p.Prime ∧ T ≤ p ∧ p ≤ T ^ 2500) :
    (∏ p ∈ s, (p : ℝ) / (p - 1 : ℕ)) ≤ Real.exp 48 := by
  calc
    (∏ p ∈ s, (p : ℝ) / (p - 1 : ℕ)) ≤
        ∏ p ∈ s, Real.exp (2 / (p : ℝ)) := by
      apply prod_le_prod₀
      · intro p hp
        have hpPrime := (hs p hp).1
        positivity
      · intro p hp
        have hpPrime := (hs p hp).1
        have hpReal : (2 : ℝ) ≤ p := by exact_mod_cast hpPrime.two_le
        have hpPredNat : 0 < p - 1 := Nat.sub_pos_of_lt hpPrime.one_lt
        have hpPred : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast hpPredNat
        have hpPos : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
        have hpSub : (p : ℝ) - 1 ≠ 0 := by nlinarith
        calc
          (p : ℝ) / (p - 1 : ℕ) = 1 + 1 / (p - 1 : ℕ) := by
            rw [Nat.cast_sub hpPrime.one_le]
            field_simp [hpSub]
            ring
          _ ≤ 1 + 2 / (p : ℝ) := by
            gcongr 1
            rw [div_le_div_iff₀ hpPred hpPos]
            rw [Nat.cast_sub hpPrime.one_le]
            norm_num
            nlinarith
          _ ≤ Real.exp (2 / (p : ℝ)) := by
            simpa [add_comm] using Real.add_one_le_exp (2 / (p : ℝ))
    _ = Real.exp (∑ p ∈ s, 2 / (p : ℝ)) := by
      rw [Real.exp_sum]
    _ ≤ Real.exp 48 := by
      rw [Real.exp_le_exp]
      calc
        (∑ p ∈ s, 2 / (p : ℝ)) = 2 * ∑ p ∈ s, 1 / (p : ℝ) := by
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro p hp
          ring
        _ ≤ 2 * 24 := mul_le_mul_of_nonneg_left
          (primeReciprocal_sum_le_twenty_four hTlarge hs) (by norm_num)
        _ = 48 := by norm_num

def primePartLE (K T : ℕ) : ℕ :=
  ∏ p ∈ K.primeFactors.filter (fun p => p ≤ T), p

def primePartLEExcluding (g K T : ℕ) : ℕ :=
  ∏ p ∈ g.primeFactors.filter (fun p => p ≤ T ∧ ¬p ∣ K), p

def intervalExceptionalProduct (K N : ℕ) : ℝ :=
  ∏ p ∈ K.primeFactors.filter (fun p => N < p), (1 + 1 / (p : ℝ))

def gcdPrimeWeight (g n : ℕ) : ℝ :=
  ∏ p ∈ g.primeFactors.filter (fun p => p ∣ n),
    (p : ℝ) / (p - 1 : ℕ)

lemma primePartLE_squarefree (K T : ℕ) : Squarefree (primePartLE K T) := by
  apply squarefree_prod_primes
  intro p hp
  exact Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1

lemma primePartLEExcluding_squarefree (g K T : ℕ) :
    Squarefree (primePartLEExcluding g K T) := by
  apply squarefree_prod_primes
  intro p hp
  exact Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1

lemma primeFactors_primePartLE (K T : ℕ) :
    (primePartLE K T).primeFactors = K.primeFactors.filter (fun p => p ≤ T) := by
  exact Nat.primeFactors_prod fun p hp =>
    Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1

lemma primeFactors_primePartLEExcluding (g K T : ℕ) :
    (primePartLEExcluding g K T).primeFactors =
      g.primeFactors.filter (fun p => p ≤ T ∧ ¬p ∣ K) := by
  exact Nat.primeFactors_prod fun p hp =>
    Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1

lemma primeParts_coprime (g K T : ℕ) :
    (primePartLE K T).Coprime (primePartLEExcluding g K T) := by
  apply Nat.coprime_of_dvd
  intro p hpPrime hpP hpH
  have hpPmem : p ∈ (primePartLE K T).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpPrime, hpP, (primePartLE_squarefree K T).ne_zero⟩
  have hpHmem : p ∈ (primePartLEExcluding g K T).primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨hpPrime, hpH, (primePartLEExcluding_squarefree g K T).ne_zero⟩
  rw [primeFactors_primePartLE] at hpPmem
  rw [primeFactors_primePartLEExcluding] at hpHmem
  exact (mem_filter.mp hpHmem).2.2
    (Nat.dvd_of_mem_primeFactors (mem_filter.mp hpPmem).1)

lemma totient_ratio_eq_primeFactors (K : ℕ) (hK : K ≠ 0) :
    (K.totient : ℝ) / K =
      ∏ p ∈ K.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hq := Nat.totient_eq_mul_prod_factors K
  have hr : (K.totient : ℝ) =
      K * ∏ p ∈ K.primeFactors, (1 - 1 / (p : ℝ)) := by
    have hr := congrArg (fun x : ℚ => (x : ℝ)) hq
    simpa [one_div] using hr
  rw [hr]
  field_simp

lemma totient_ratio_mul_primeFactorProduct (K : ℕ) (hK : K ≠ 0) :
    ((K.totient : ℝ) / K) *
        (∏ p ∈ K.primeFactors, (p : ℝ) / (p - 1 : ℕ)) = 1 := by
  rw [totient_ratio_eq_primeFactors K hK, ← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hpPos : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
  have hpReal : (2 : ℝ) ≤ p := by exact_mod_cast hpPrime.two_le
  have hpSub : (p : ℝ) - 1 ≠ 0 := by nlinarith
  rw [Nat.cast_sub hpPrime.one_le]
  field_simp [hpSub]
  ring

lemma fullSelbergG_primePartLE (K T : ℕ) :
    fullSelbergG (primePartLE K T) =
      ∏ p ∈ K.primeFactors.filter (fun p => p ≤ T),
        (p : ℝ) / (p - 1 : ℕ) := by
  rw [fullSelbergG_eq_prod_primeFactors (primePartLE_squarefree K T),
    primeFactors_primePartLE]
  apply prod_congr rfl
  intro p hp
  exact fullSelbergG_prime
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)

lemma inv_fullSelbergG_primePartLE_le {K N T : ℕ} (hK : K ≠ 0)
    (hTlarge : 10 ^ 2000 < T) (hTN : T ≤ N) (hNT : N ≤ T ^ 2500) :
    (fullSelbergG (primePartLE K T))⁻¹ ≤
      3 * Real.exp 48 * ((K.totient : ℝ) / K) * intervalExceptionalProduct K N := by
  let small := K.primeFactors.filter fun p => p ≤ T
  let medium := K.primeFactors.filter fun p => T < p ∧ p ≤ N
  let large := K.primeFactors.filter fun p => N < p
  have hpartition : K.primeFactors = small ∪ medium ∪ large := by
    ext p
    dsimp only [small, medium, large]
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hpK
      by_cases hpT : p ≤ T
      · exact Or.inl (Or.inl ⟨hpK, hpT⟩)
      · have hTp : T < p := Nat.lt_of_not_ge hpT
        by_cases hpN : p ≤ N
        · exact Or.inl (Or.inr ⟨hpK, hTp, hpN⟩)
        · exact Or.inr ⟨hpK, Nat.lt_of_not_ge hpN⟩
    · rintro ((hp | hp) | hp) <;> exact hp.1
  have hsmallMedium : Disjoint small medium := by
    rw [Finset.disjoint_left]
    intro p hpSmall hpMedium
    simp [small, medium] at hpSmall hpMedium
    omega
  have hsmallLarge : Disjoint small large := by
    rw [Finset.disjoint_left]
    intro p hpSmall hpLarge
    simp [small, large] at hpSmall hpLarge
    omega
  have hmediumLarge : Disjoint medium large := by
    rw [Finset.disjoint_left]
    intro p hpMedium hpLarge
    simp [medium, large] at hpMedium hpLarge
    omega
  let factor : ℕ → ℝ := fun p => (p : ℝ) / (p - 1 : ℕ)
  have hall : (∏ p ∈ K.primeFactors, factor p) =
      (∏ p ∈ small, factor p) * (∏ p ∈ medium, factor p) *
        ∏ p ∈ large, factor p := by
    rw [hpartition, prod_union ((Finset.disjoint_union_left).2
      ⟨hsmallLarge, hmediumLarge⟩), prod_union hsmallMedium]
  have hsmall : fullSelbergG (primePartLE K T) = ∏ p ∈ small, factor p := by
    exact fullSelbergG_primePartLE K T
  have hsmallPos : 0 < ∏ p ∈ small, factor p := by
    apply prod_pos
    intro p hp
    have hpPrime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    exact div_pos (by exact_mod_cast hpPrime.pos)
      (by exact_mod_cast Nat.sub_pos_of_lt hpPrime.one_lt)
  have hratioEq : ((K.totient : ℝ) / K) *
      ((∏ p ∈ small, factor p) * (∏ p ∈ medium, factor p) *
        ∏ p ∈ large, factor p) = 1 := by
    rw [← hall]
    exact totient_ratio_mul_primeFactorProduct K hK
  have hinv : (∏ p ∈ small, factor p)⁻¹ =
      ((K.totient : ℝ) / K) * (∏ p ∈ medium, factor p) *
        ∏ p ∈ large, factor p := by
    rw [← one_div]
    apply (div_eq_iff hsmallPos.ne').2
    nlinarith [hratioEq]
  have hmedium : (∏ p ∈ medium, factor p) ≤ Real.exp 48 := by
    apply primeFactorProduct_le_exp_48 hTlarge
    intro p hp
    have hpData := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hpData.1, hpData.2.1.le,
      hpData.2.2.trans hNT⟩
  have hlarge : (∏ p ∈ large, factor p) ≤
      3 * intervalExceptionalProduct K N := by
    change (∏ p ∈ large, (p : ℝ) / (p - 1 : ℕ)) ≤ _
    rw [intervalExceptionalProduct]
    apply prod_div_pred_le_three_mul_prod_one_add_inv
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
  rw [hsmall, hinv]
  have hratioNonneg : 0 ≤ (K.totient : ℝ) / K := by positivity
  have hmediumNonneg : 0 ≤ ∏ p ∈ medium, factor p := by
    apply prod_nonneg
    intro p hp
    positivity
  calc
    ((K.totient : ℝ) / K) * (∏ p ∈ medium, factor p) *
        ∏ p ∈ large, factor p ≤
      ((K.totient : ℝ) / K) * Real.exp 48 *
        (3 * intervalExceptionalProduct K N) := by
      gcongr
    _ = 3 * Real.exp 48 * ((K.totient : ℝ) / K) *
        intervalExceptionalProduct K N := by ring

lemma one_le_three_mul_ratio_exceptional {K N : ℕ} (hK : K ≠ 0) (hN : 1 ≤ N) :
    1 ≤ 3 * N * ((K.totient : ℝ) / K) * intervalExceptionalProduct K N := by
  let small := K.primeFactors.filter fun p => p ≤ N
  let large := K.primeFactors.filter fun p => N < p
  have hpartition : K.primeFactors = small ∪ large := by
    ext p
    dsimp only [small, large]
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases le_or_gt p N with hpN | hNp
      · exact Or.inl ⟨hp, hpN⟩
      · exact Or.inr ⟨hp, hNp⟩
    · rintro (hp | hp) <;> exact hp.1
  have hdisjoint : Disjoint small large := by
    rw [Finset.disjoint_left]
    intro p hpSmall hpLarge
    simp [small, large] at hpSmall hpLarge
    omega
  let factor : ℕ → ℝ := fun p => (p : ℝ) / (p - 1 : ℕ)
  have hall : (∏ p ∈ K.primeFactors, factor p) =
      (∏ p ∈ small, factor p) * ∏ p ∈ large, factor p := by
    rw [hpartition, prod_union hdisjoint]
  have hsmall : (∏ p ∈ small, factor p) ≤ N := by
    rw [← fullSelbergG_primePartLE K N]
    apply fullSelbergG_le_cutoff (primePartLE_squarefree K N) hN
    intro p hp
    rw [primeFactors_primePartLE] at hp
    exact (mem_filter.mp hp).2
  have hlarge : (∏ p ∈ large, factor p) ≤
      3 * intervalExceptionalProduct K N := by
    rw [intervalExceptionalProduct]
    apply prod_div_pred_le_three_mul_prod_one_add_inv
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
  have hratio := totient_ratio_mul_primeFactorProduct K hK
  rw [hall] at hratio
  have hratioNonneg : 0 ≤ (K.totient : ℝ) / K := by positivity
  have hsmallNonneg : 0 ≤ ∏ p ∈ small, factor p := by
    apply prod_nonneg
    intro p hp
    positivity
  calc
    1 = ((K.totient : ℝ) / K) *
        ((∏ p ∈ small, factor p) * ∏ p ∈ large, factor p) := hratio.symm
    _ ≤ ((K.totient : ℝ) / K) * (N * (3 * intervalExceptionalProduct K N)) := by
      gcongr
    _ = 3 * N * ((K.totient : ℝ) / K) * intervalExceptionalProduct K N := by ring

lemma gcdPrimeWeight_le_exp_48_mul_divisorWeight {g K n N T : ℕ}
    (hcop : K.Coprime n) (hn : n ≠ 0) (hnN : n ≤ N)
    (hTlarge : 10 ^ 2000 < T) (hNT : N ≤ T ^ 2500) :
    gcdPrimeWeight g n ≤
      Real.exp 48 * divisorWeight (primePartLEExcluding g K T) n := by
  let all := g.primeFactors.filter fun p => p ∣ n
  let small := all.filter fun p => p ≤ T
  let large := all.filter fun p => T < p
  have hpartition : all = small ∪ large := by
    ext p
    dsimp only [small, large]
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases le_or_gt p T with hpT | hTp
      · exact Or.inl ⟨hp, hpT⟩
      · exact Or.inr ⟨hp, hTp⟩
    · rintro (hp | hp) <;> exact hp.1
  have hdisjoint : Disjoint small large := by
    rw [Finset.disjoint_left]
    intro p hpSmall hpLarge
    simp [small, large] at hpSmall hpLarge
    omega
  have hsmall : small =
      (primePartLEExcluding g K T).primeFactors.filter (fun p => p ∣ n) := by
    rw [primeFactors_primePartLEExcluding]
    ext p
    simp only [small, all, mem_filter]
    constructor
    · rintro ⟨⟨hpG, hpn⟩, hpT⟩
      refine ⟨⟨hpG, hpT, ?_⟩, hpn⟩
      intro hpK
      exact (Nat.prime_of_mem_primeFactors hpG).not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpK hpn)
    · rintro ⟨⟨hpG, hpT, hpK⟩, hpn⟩
      exact ⟨⟨hpG, hpn⟩, hpT⟩
  have hlarge : (∏ p ∈ large, (p : ℝ) / (p - 1 : ℕ)) ≤ Real.exp 48 := by
    apply primeFactorProduct_le_exp_48 hTlarge
    intro p hp
    have hpData := mem_filter.mp hp
    have hpAll := mem_filter.mp hpData.1
    have hpPrime := Nat.prime_of_mem_primeFactors hpAll.1
    have hpLeN : p ≤ N :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpAll.2).trans hnN
    exact ⟨hpPrime, hpData.2.le, hpLeN.trans hNT⟩
  rw [gcdPrimeWeight, show g.primeFactors.filter (fun p => p ∣ n) = all from rfl,
    hpartition, prod_union hdisjoint, divisorWeight_eq_prod
      (primePartLEExcluding_squarefree g K T) hn, ← hsmall]
  have hsmallNonneg : 0 ≤ ∏ p ∈ small, (p : ℝ) / (p - 1 : ℕ) := by
    apply prod_nonneg
    intro p hp
    positivity
  nlinarith

lemma primePartLE_dvd (K T : ℕ) : primePartLE K T ∣ K := by
  exact (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd K)

def pollingtonVaughanSieveConstant : ℝ :=
  9 * (((10 ^ 2000 + 1) ^ 102 : ℕ) : ℝ) + 21 * Real.exp 96

lemma pollingtonVaughanSieveConstant_nonneg : 0 ≤ pollingtonVaughanSieveConstant := by
  rw [pollingtonVaughanSieveConstant]
  positivity

theorem weighted_coprime_sum_le_pollingtonVaughan
    (g K N : ℕ) (hK : K ≠ 0) :
    (∑ n ∈ Ico 1 (1 + N), if K.Coprime n then gcdPrimeWeight g n else 0) ≤
      pollingtonVaughanSieveConstant * N * ((K.totient : ℝ) / K) *
        intervalExceptionalProduct K N := by
  by_cases hNzero : N = 0
  · simp [hNzero]
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hNzero
  let B : ℕ := (10 ^ 2000 + 1) ^ 102
  by_cases hsmallN : N < B
  · have hweight (n : ℕ) (hn : n ∈ Ico 1 (1 + N)) :
        gcdPrimeWeight g n = divisorWeight (primePartLE g N) n := by
      have hnPos : n ≠ 0 := by
        exact Nat.ne_of_gt (mem_Ico.mp hn).1
      rw [gcdPrimeWeight, divisorWeight_eq_prod (primePartLE_squarefree g N) hnPos,
        primeFactors_primePartLE]
      apply prod_congr
      · ext p
        simp only [mem_filter]
        constructor
        · intro hp
          have hnN : n ≤ N := Nat.lt_succ_iff.mp (by
            simpa [Nat.add_comm] using (mem_Ico.mp hn).2)
          exact ⟨⟨hp.1, (Nat.le_of_dvd (Nat.pos_of_ne_zero hnPos) hp.2).trans
            hnN⟩, hp.2⟩
        · intro hp
          exact ⟨hp.1.1, hp.2⟩
      · intro p hp
        rfl
    have hsum :
        (∑ n ∈ Ico 1 (1 + N), if K.Coprime n then gcdPrimeWeight g n else 0) ≤
          3 * N := by
      calc
        (∑ n ∈ Ico 1 (1 + N),
            if K.Coprime n then gcdPrimeWeight g n else 0) ≤
            ∑ n ∈ Ico 1 (1 + N), divisorWeight (primePartLE g N) n := by
          apply sum_le_sum
          intro n hn
          by_cases hcop : K.Coprime n
          · rw [if_pos hcop, hweight n hn]
          · rw [if_neg hcop]
            exact divisorWeight_nonneg (primePartLE_squarefree g N)
        _ ≤ 3 * N := sum_divisorWeight_le_three_mul _ _ (primePartLE_squarefree g N)
    have hlower := one_le_three_mul_ratio_exceptional hK hN
    have hB : (N : ℝ) ≤ B := by exact_mod_cast hsmallN.le
    have hratioNonneg : 0 ≤ (K.totient : ℝ) / K := by positivity
    have hexceptionalNonneg : 0 ≤ intervalExceptionalProduct K N := by
      apply prod_nonneg
      intro p hp
      exact add_nonneg zero_le_one (one_div_nonneg.mpr (Nat.cast_nonneg p))
    calc
      (∑ n ∈ Ico 1 (1 + N), if K.Coprime n then gcdPrimeWeight g n else 0) ≤
          3 * N := hsum
      _ ≤ (9 * (B : ℝ)) * N * ((K.totient : ℝ) / K) *
          intervalExceptionalProduct K N := by
        have hNnonneg : (0 : ℝ) ≤ N := by positivity
        calc
          (3 : ℝ) * N ≤ (3 * N) *
              (3 * N * ((K.totient : ℝ) / K) * intervalExceptionalProduct K N) :=
            by
              simpa using mul_le_mul_of_nonneg_left hlower
                (show (0 : ℝ) ≤ 3 * (N : ℝ) from
                  mul_nonneg (by norm_num) hNnonneg)
          _ = 9 * N * N * ((K.totient : ℝ) / K) *
              intervalExceptionalProduct K N := by ring
          _ ≤ 9 * B * N * ((K.totient : ℝ) / K) *
              intervalExceptionalProduct K N := by
            gcongr
          _ = (9 * (B : ℝ)) * N * ((K.totient : ℝ) / K) *
              intervalExceptionalProduct K N := by ring
      _ ≤ pollingtonVaughanSieveConstant * N * ((K.totient : ℝ) / K) *
          intervalExceptionalProduct K N := by
        have hconstant : 9 * (B : ℝ) ≤ pollingtonVaughanSieveConstant := by
          rw [pollingtonVaughanSieveConstant]
          exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.exp_pos 96).le)
        gcongr
  · have hlargeN : B ≤ N := Nat.le_of_not_gt hsmallN
    let T := sieveRoot N
    have hbase : 10 ^ 2000 + 1 ≤ T := large_base_le_sieveRoot hlargeN
    have hTlarge : 10 ^ 2000 < T := lt_of_lt_of_le (by omega) hbase
    have hTthree : 3 ≤ T := by
      have : 3 ≤ 10 ^ 2000 + 1 := by
        calc
          3 ≤ 10 + 1 := by norm_num
          _ ≤ 10 ^ 2000 + 1 := Nat.add_le_add_right
            (le_self_pow (by norm_num) (by norm_num)) 1
      exact this.trans hbase
    have hpower : T ^ 102 ≤ N := sieveRoot_pow_le N
    have hTN : T ≤ N := Nat.findGreatest_le N
    have hNT204 : N < T ^ 204 := lt_sieveRoot_pow_204 (by omega)
    have hNT : N ≤ T ^ 2500 := by
      exact hNT204.le.trans (pow_le_pow_right₀ (by omega) (by norm_num))
    let P := primePartLE K T
    let H := primePartLEExcluding g K T
    have hP : Squarefree P := primePartLE_squarefree K T
    have hH : Squarefree H := primePartLEExcluding_squarefree g K T
    have hPH : P.Coprime H := primeParts_coprime g K T
    have hPprime : ∀ p ∈ P.primeFactors, p ≤ T := by
      intro p hp
      rw [primeFactors_primePartLE] at hp
      exact (mem_filter.mp hp).2
    have hHprime : ∀ p ∈ H.primeFactors, p ≤ T := by
      intro p hp
      rw [primeFactors_primePartLEExcluding] at hp
      exact (mem_filter.mp hp).2.1
    have hweighted := weighted_coprime_sum_le_seven_mul_div_fullSelbergG
      hP hH hPH hTthree hPprime hHprime hpower
    have htermwise :
        (∑ n ∈ Ico 1 (1 + N), if K.Coprime n then gcdPrimeWeight g n else 0) ≤
          Real.exp 48 *
            ∑ n ∈ Ico 1 (1 + N), if P.Coprime n then divisorWeight H n else 0 := by
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      by_cases hcop : K.Coprime n
      · rw [if_pos hcop]
        have hPcop : P.Coprime n :=
          hcop.of_dvd_left (by simpa [P] using primePartLE_dvd K T)
        rw [if_pos hPcop]
        have hnN : n ≤ N := Nat.lt_succ_iff.mp (by
          simpa [Nat.add_comm] using (mem_Ico.mp hn).2)
        exact gcdPrimeWeight_le_exp_48_mul_divisorWeight hcop
          (Nat.ne_of_gt (mem_Ico.mp hn).1) hnN hTlarge hNT
      · rw [if_neg hcop]
        by_cases hPcop : P.Coprime n
        · rw [if_pos hPcop]
          exact mul_nonneg (Real.exp_pos 48).le (divisorWeight_nonneg hH)
        · simp [hPcop]
    have hinv := inv_fullSelbergG_primePartLE_le hK hTlarge hTN hNT
    have hratioNonneg : 0 ≤ (K.totient : ℝ) / K := by positivity
    have hexceptionalNonneg : 0 ≤ intervalExceptionalProduct K N := by
      apply prod_nonneg
      intro p hp
      exact add_nonneg zero_le_one (one_div_nonneg.mpr (Nat.cast_nonneg p))
    calc
      (∑ n ∈ Ico 1 (1 + N), if K.Coprime n then gcdPrimeWeight g n else 0) ≤
          Real.exp 48 *
            ∑ n ∈ Ico 1 (1 + N), if P.Coprime n then divisorWeight H n else 0 :=
        htermwise
      _ ≤ Real.exp 48 * (7 * (N : ℝ) / fullSelbergG P) := by
        gcongr
      _ ≤ 21 * Real.exp 96 * N * ((K.totient : ℝ) / K) *
          intervalExceptionalProduct K N := by
        rw [div_eq_mul_inv]
        calc
          Real.exp 48 * (7 * (N : ℝ) * (fullSelbergG P)⁻¹) ≤
              Real.exp 48 * (7 * (N : ℝ) *
                (3 * Real.exp 48 * ((K.totient : ℝ) / K) *
                  intervalExceptionalProduct K N)) := by
            gcongr
          _ = 21 * Real.exp 96 * N * ((K.totient : ℝ) / K) *
              intervalExceptionalProduct K N := by
            rw [show Real.exp 96 = Real.exp 48 * Real.exp 48 by
              rw [← Real.exp_add]
              norm_num]
            ring
      _ ≤ pollingtonVaughanSieveConstant * N * ((K.totient : ℝ) / K) *
          intervalExceptionalProduct K N := by
        have hconstant : 21 * Real.exp 96 ≤ pollingtonVaughanSieveConstant := by
          rw [pollingtonVaughanSieveConstant]
          exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        gcongr

end

end Submission.Sieve
