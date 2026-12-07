import Submission.SymbolLimit
import Submission.OnsagerSeries

open MeasureTheory
open scoped BigOperators

namespace Submission.SymbolIntegral

open OnsagerSeries

noncomputable def circleCosMoment (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..2 * Real.pi, Real.cos x ^ n

theorem circleCosMoment_zero : circleCosMoment 0 = 2 * Real.pi := by
  simp [circleCosMoment]

theorem circleCosMoment_succ_succ (n : ℕ) :
    circleCosMoment (n + 2) =
      (n + 1 : ℝ) / (n + 2 : ℝ) * circleCosMoment n := by
  rw [circleCosMoment, circleCosMoment,
    integral_cos_pow]
  simp

theorem circleCosMoment_even (n : ℕ) :
    circleCosMoment (2 * n) = 2 * Real.pi * wallisCoeff n := by
  induction n with
  | zero => simp [circleCosMoment_zero, wallisCoeff]
  | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by omega,
        circleCosMoment_succ_succ, ih, wallisCoeff_succ]
      norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      ring

theorem circleCosMoment_one : circleCosMoment 1 = 0 := by
  rw [circleCosMoment]
  simp

theorem circleCosMoment_odd (n : ℕ) :
    circleCosMoment (2 * n + 1) = 0 := by
  induction n with
  | zero => simpa using circleCosMoment_one
  | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
        circleCosMoment_succ_succ, ih, mul_zero]

noncomputable def unitCosMoment (n : ℕ) : ℝ :=
  ∫ x in Set.Ico (0 : ℝ) 1, Real.cos (2 * Real.pi * x) ^ n

theorem two_pi_mul_unitCosMoment (n : ℕ) :
    2 * Real.pi * unitCosMoment n = circleCosMoment n := by
  rw [unitCosMoment, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simpa [circleCosMoment, mul_assoc] using
    (intervalIntegral.smul_integral_comp_mul_add
      (f := fun x : ℝ => Real.cos x ^ n) (a := 0) (b := 1)
      (2 * Real.pi) 0)

theorem unitCosMoment_even (n : ℕ) :
    unitCosMoment (2 * n) = wallisCoeff n := by
  have h := two_pi_mul_unitCosMoment (2 * n)
  rw [circleCosMoment_even] at h
  exact (mul_left_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero) h)

theorem unitCosMoment_odd (n : ℕ) :
    unitCosMoment (2 * n + 1) = 0 := by
  have h := two_pi_mul_unitCosMoment (2 * n + 1)
  rw [circleCosMoment_odd] at h
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (by norm_num) Real.pi_ne_zero)

/-- Integrals of separated functions on the half-open unit square factor as
the product of their one-dimensional integrals. -/
theorem integral_unitBox_mul_eval (f g : ℝ → ℝ) :
    (∫ p in SymbolLimit.unitBox, f (p 0) * g (p 1)) =
      (∫ x in Set.Ico (0 : ℝ) 1, f x) *
        ∫ y in Set.Ico (0 : ℝ) 1, g y := by
  rw [SymbolLimit.unitBox, MeasureTheory.volume_pi,
    Measure.restrict_pi_pi (fun _ : Fin 2 => (volume : Measure ℝ))
      (fun _ => Set.Ico (0 : ℝ) 1)]
  have hfun : (fun p : Fin 2 → ℝ => f (p 0) * g (p 1)) =
      fun p => ∏ i : Fin 2, if i = 0 then f (p i) else g (p i) := by
    funext p
    simp [Fin.prod_univ_two]
  rw [hfun]
  simpa [Fin.prod_univ_two] using
    (MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin 2 => (volume : Measure ℝ).restrict (Set.Ico 0 1))
      (fun (i : Fin 2) (x : ℝ) => if i = 0 then f x else g x))

theorem integral_unitBox_const (c : ℝ) :
    (∫ _p in SymbolLimit.unitBox, c) = c := by
  simpa using integral_unitBox_mul_eval (fun _ => c) (fun _ => 1)

/-- Moments of the sum of the two coordinate cosines on the unit square. -/
noncomputable def unitCosSumMoment (n : ℕ) : ℝ :=
  ∫ p in SymbolLimit.unitBox,
    (Real.cos (2 * Real.pi * p 0) + Real.cos (2 * Real.pi * p 1)) ^ n

theorem unitCosSumMoment_eq_sum (n : ℕ) :
    unitCosSumMoment n =
      ∑ j ∈ Finset.range (n + 1),
        unitCosMoment j * unitCosMoment (n - j) * (n.choose j : ℝ) := by
  rw [unitCosSumMoment]
  simp_rw [add_pow]
  rw [MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [MeasureTheory.integral_mul_const]
    congr 1
    exact integral_unitBox_mul_eval
      (fun x => Real.cos (2 * Real.pi * x) ^ j)
      (fun x => Real.cos (2 * Real.pi * x) ^ (n - j))
  · intro j hj
    apply (ContinuousOn.integrableOn_compact
      (isCompact_Icc : IsCompact
        (Set.Icc (fun _ : Fin 2 => (0 : ℝ)) (fun _ => (1 : ℝ))))
      (by fun_prop)).mono_set
    intro p hp
    constructor
    · intro i
      exact (hp i (Set.mem_univ i)).1
    · intro i
      exact (hp i (Set.mem_univ i)).2.le

theorem choose_even_centralBinom_identity (n k : ℕ) (hk : k ≤ n) :
    ((2 * n).choose (2 * k) : ℝ) * (Nat.centralBinom k : ℝ) *
        (Nat.centralBinom (n - k) : ℝ) =
      (Nat.centralBinom n : ℝ) * (n.choose k : ℝ) ^ 2 := by
  rw [Nat.centralBinom_eq_two_mul_choose,
    Nat.centralBinom_eq_two_mul_choose,
    Nat.centralBinom_eq_two_mul_choose]
  rw [Nat.cast_choose ℝ (Nat.mul_le_mul_left 2 hk),
    Nat.cast_choose ℝ (by omega : k ≤ 2 * k),
    Nat.cast_choose ℝ (by omega : n - k ≤ 2 * (n - k)),
    Nat.cast_choose ℝ (by omega : n ≤ 2 * n),
    Nat.cast_choose ℝ hk]
  simp only [show 2 * n - 2 * k = 2 * (n - k) by omega,
    show 2 * k - k = k by omega,
    show 2 * (n - k) - (n - k) = n - k by omega,
    show 2 * n - n = n by omega]
  field_simp

theorem choose_even_wallis_identity (n k : ℕ) (hk : k ≤ n) :
    wallisCoeff k * wallisCoeff (n - k) * (2 * n).choose (2 * k) =
      wallisCoeff n * (n.choose k : ℝ) ^ 2 := by
  rw [wallisCoeff_eq_centralBinom, wallisCoeff_eq_centralBinom,
    wallisCoeff_eq_centralBinom]
  have hpow : (4 : ℝ) ^ k * 4 ^ (n - k) = 4 ^ n := by
    rw [← pow_add]
    congr
    omega
  field_simp
  rw [hpow]
  calc
    (k.centralBinom : ℝ) * (n - k).centralBinom *
          ((2 * n).choose (2 * k) : ℝ) * 4 ^ n =
        (((2 * n).choose (2 * k) : ℝ) * k.centralBinom *
          (n - k).centralBinom) * 4 ^ n := by ring
    _ = ((n.centralBinom : ℝ) * (n.choose k : ℝ) ^ 2) * 4 ^ n := by
      rw [choose_even_centralBinom_identity n k hk]
    _ = 4 ^ n * (n.centralBinom : ℝ) * (n.choose k : ℝ) ^ 2 := by ring

theorem unitCosSumMoment_odd (n : ℕ) :
    unitCosSumMoment (2 * n + 1) = 0 := by
  rw [unitCosSumMoment_eq_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hjle : j ≤ 2 * n + 1 := by
    simpa only [Finset.mem_range, Nat.lt_add_one_iff] using hj
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have hk : k ≤ n := by omega
    rw [show 2 * n + 1 - 2 * k = 2 * (n - k) + 1 by omega,
      unitCosMoment_odd]
    ring
  · rw [unitCosMoment_odd]
    ring

theorem unitCosSumMoment_even (n : ℕ) :
    unitCosSumMoment (2 * n) = 4 ^ n * wallisCoeff n ^ 2 := by
  rw [unitCosSumMoment_eq_sum]
  let term : ℕ → ℝ := fun j =>
    unitCosMoment j * unitCosMoment (2 * n - j) * ((2 * n).choose j : ℝ)
  change (∑ j ∈ Finset.range (2 * n + 1), term j) = _
  have hfilter :
      (∑ j ∈ Finset.range (2 * n + 1), term j) =
        ∑ j ∈ (Finset.range (2 * n + 1)).filter Even, term j := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases heven : Even j
    · simp [heven]
    · rw [if_neg heven]
      have hodd : Odd j := Nat.not_even_iff_odd.mp heven
      rcases hodd with ⟨k, rfl⟩
      simp [term, unitCosMoment_odd]
  rw [hfilter]
  have hevenSum :
      (∑ j ∈ (Finset.range (2 * n + 1)).filter Even, term j) =
        ∑ k ∈ Finset.range (n + 1),
          wallisCoeff n * (n.choose k : ℝ) ^ 2 := by
    symm
    refine Finset.sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter]
      have hk' : k ≤ n := by
        simpa only [Finset.mem_range, Nat.lt_add_one_iff] using hk
      exact ⟨by simp only [Finset.mem_range]; omega, ⟨k, by omega⟩⟩
    · intro a ha b hb hab
      omega
    · intro j hj
      rw [Finset.mem_filter] at hj
      rcases hj.2 with ⟨k, hk⟩
      refine ⟨k, ?_, ?_⟩
      · simp only [Finset.mem_range, Nat.lt_add_one_iff]
        simp only [Finset.mem_range] at hj
        omega
      · omega
    · intro k hk
      have hk' : k ≤ n := by
        simpa only [Finset.mem_range, Nat.lt_add_one_iff] using hk
      simp only [term]
      rw [show 2 * n - 2 * k = 2 * (n - k) by omega,
        unitCosMoment_even, unitCosMoment_even,
        choose_even_wallis_identity n k hk']
  rw [hevenSum, ← Finset.mul_sum]
  have hsumcast :
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) ^ 2) =
        ((2 * n).choose n : ℝ) := by
    exact_mod_cast Nat.sum_range_choose_sq n
  rw [hsumcast, ← Nat.centralBinom_eq_two_mul_choose,
    wallisCoeff_eq_centralBinom]
  field_simp

/-- Onsager's elliptic modulus in the high-temperature edge variable. -/
noncomputable def ellipticModulus (t : ℝ) : ℝ :=
  4 * t * (1 - t ^ 2) / (1 + t ^ 2) ^ 2

theorem abs_ellipticModulus_le_half {t : ℝ} (ht : |t| ≤ 1 / 8) :
    |ellipticModulus t| ≤ 1 / 2 := by
  have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    have hmul : |t| * |t| ≤ (1 / 8 : ℝ) * (1 / 8) :=
      mul_le_mul ht ht (abs_nonneg t) (by norm_num)
    nlinarith [sq_abs t]
  have hone : 0 ≤ 1 - t ^ 2 := by nlinarith [sq_nonneg t]
  have honeAbs : |1 - t ^ 2| ≤ 1 := by
    rw [abs_of_nonneg hone]
    nlinarith [sq_nonneg t]
  have hnum : |4 * t * (1 - t ^ 2)| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    calc
      4 * |t| * |1 - t ^ 2| ≤ 4 * (1 / 8 : ℝ) * 1 := by gcongr
      _ = 1 / 2 := by norm_num
  have hden : 1 ≤ |(1 + t ^ 2) ^ 2| := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  rw [ellipticModulus, abs_div]
  exact (div_le_self (abs_nonneg _) hden).trans hnum

theorem squareSymbol_eq_ellipticModulus (t x y : ℝ) :
    SymbolLimit.squareSymbol t x y =
      (1 + t ^ 2) ^ 2 *
        (1 - ellipticModulus t / 2 *
          (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y))) := by
  rw [ellipticModulus, SymbolLimit.squareSymbol]
  field_simp
  ring

noncomputable def normalizedLogTerm (κ : ℝ) (n : ℕ) (p : Fin 2 → ℝ) : ℝ :=
  -((κ / 2 *
      (Real.cos (2 * Real.pi * p 0) + Real.cos (2 * Real.pi * p 1))) ^ (n + 1) /
    ((n + 1 : ℕ) : ℝ))

theorem abs_normalizedArgument_le_half {κ : ℝ} (hκ : |κ| ≤ 1 / 2)
    (p : Fin 2 → ℝ) :
    |κ / 2 *
        (Real.cos (2 * Real.pi * p 0) + Real.cos (2 * Real.pi * p 1))| ≤
      1 / 2 := by
  have hsum :
      |Real.cos (2 * Real.pi * p 0) + Real.cos (2 * Real.pi * p 1)| ≤ 2 := by
    calc
      _ ≤ |Real.cos (2 * Real.pi * p 0)| +
          |Real.cos (2 * Real.pi * p 1)| := abs_add_le _ _
      _ ≤ 2 := by
        linarith [Real.abs_cos_le_one (2 * Real.pi * p 0),
          Real.abs_cos_le_one (2 * Real.pi * p 1)]
  rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    |κ| / 2 *
        |Real.cos (2 * Real.pi * p 0) + Real.cos (2 * Real.pi * p 1)| ≤
      (1 / 2 : ℝ) / 2 * 2 := by gcongr
    _ = 1 / 2 := by norm_num

theorem norm_normalizedLogTerm_le {κ : ℝ} (hκ : |κ| ≤ 1 / 2)
    (n : ℕ) (p : Fin 2 → ℝ) :
    ‖normalizedLogTerm κ n p‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  rw [normalizedLogTerm, Real.norm_eq_abs, abs_neg, abs_div, abs_pow]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
  calc
    |κ / 2 *
        (Real.cos (2 * Real.pi * p 0) + Real.cos (2 * Real.pi * p 1))| ^
          (n + 1) / ((n + 1 : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) ^ (n + 1) / 1 := by
      gcongr
      exact abs_normalizedArgument_le_half hκ p
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    _ = (1 / 2 : ℝ) ^ (n + 1) := by ring

theorem hasSum_integral_normalizedLogTerm {κ : ℝ} (hκ : |κ| ≤ 1 / 2) :
    HasSum
      (fun n : ℕ => ∫ p in SymbolLimit.unitBox, normalizedLogTerm κ n p)
      (∫ p in SymbolLimit.unitBox,
        Real.log (1 - κ / 2 *
          (Real.cos (2 * Real.pi * p 0) + Real.cos (2 * Real.pi * p 1)))) := by
  let bound : ℕ → (Fin 2 → ℝ) → ℝ :=
    fun n _ => (1 / 2 : ℝ) ^ (n + 1)
  apply MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ := volume.restrict SymbolLimit.unitBox) bound
  · intro n
    exact (by
      unfold normalizedLogTerm
      fun_prop : Continuous (normalizedLogTerm κ n)).aestronglyMeasurable
  · intro n
    exact Filter.Eventually.of_forall fun p => norm_normalizedLogTerm_le hκ n p
  · exact Filter.Eventually.of_forall fun p => by
      dsimp [bound]
      simpa only [pow_succ'] using
        (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left
          (1 / 2 : ℝ)
  · have hconst : (fun p : Fin 2 → ℝ => ∑' n, bound n p) =
        fun _ => ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) := rfl
    rw [hconst]
    apply (ContinuousOn.integrableOn_compact
      (isCompact_Icc : IsCompact
        (Set.Icc (fun _ : Fin 2 => (0 : ℝ)) (fun _ => (1 : ℝ))))
      continuousOn_const).mono_set
    intro p hp
    constructor
    · intro i
      exact (hp i (Set.mem_univ i)).1
    · intro i
      exact (hp i (Set.mem_univ i)).2.le
  · exact Filter.Eventually.of_forall fun p => by
      have harg :
          |κ / 2 *
            (Real.cos (2 * Real.pi * p 0) + Real.cos (2 * Real.pi * p 1))| < 1 :=
        (abs_normalizedArgument_le_half hκ p).trans_lt (by norm_num)
      simpa only [normalizedLogTerm, Nat.cast_add, Nat.cast_one, neg_neg] using
        (Real.hasSum_pow_div_log_of_abs_lt_one harg).neg

theorem integral_normalizedLogTerm (κ : ℝ) (n : ℕ) :
    (∫ p in SymbolLimit.unitBox, normalizedLogTerm κ n p) =
      (-((κ / 2) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) *
        unitCosSumMoment (n + 1) := by
  have hfun :
      (fun p : Fin 2 → ℝ => normalizedLogTerm κ n p) =
        fun p => (-((κ / 2) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) *
          (Real.cos (2 * Real.pi * p 0) +
            Real.cos (2 * Real.pi * p 1)) ^ (n + 1) := by
    funext p
    rw [normalizedLogTerm]
    rw [mul_pow]
    ring
  rw [hfun, MeasureTheory.integral_const_mul]
  rfl

theorem integral_normalizedLogTerm_even (κ : ℝ) (k : ℕ) :
    (∫ p in SymbolLimit.unitBox, normalizedLogTerm κ (2 * k) p) = 0 := by
  rw [integral_normalizedLogTerm,
    show 2 * k + 1 = 2 * k + 1 by rfl, unitCosSumMoment_odd]
  ring

theorem integral_normalizedLogTerm_odd (κ : ℝ) (k : ℕ) :
    (∫ p in SymbolLimit.unitBox, normalizedLogTerm κ (2 * k + 1) p) =
      -(seriesCoeff k * (κ ^ 2) ^ (k + 1)) / 2 := by
  rw [integral_normalizedLogTerm,
    show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
    unitCosSumMoment_even, seriesCoeff]
  norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hpow :
      (κ / 2) ^ (2 * (k + 1)) * 4 ^ (k + 1) =
        (κ ^ 2) ^ (k + 1) := by
    rw [show (κ / 2) ^ (2 * (k + 1)) = ((κ / 2) ^ 2) ^ (k + 1) by
      rw [pow_mul], ← mul_pow]
    congr 1
    ring
  calc
    (-((κ / 2) ^ (2 * (k + 1)) / (2 * (↑k + 1)))) *
          (4 ^ (k + 1) * wallisCoeff (k + 1) ^ 2) =
        -(((κ / 2) ^ (2 * (k + 1)) * 4 ^ (k + 1)) *
          wallisCoeff (k + 1) ^ 2 / (2 * (↑k + 1))) := by ring
    _ = -((κ ^ 2) ^ (k + 1) * wallisCoeff (k + 1) ^ 2 /
          (2 * (↑k + 1))) := by rw [hpow]
    _ = -(wallisCoeff (k + 1) ^ 2 / (↑k + 1) *
          (κ ^ 2) ^ (k + 1)) / 2 := by
      field_simp

set_option maxHeartbeats 1000000 in
theorem integral_log_normalized_eq_criticalSeries
    {κ u : ℝ} (hκ : |κ| ≤ 1 / 2) (hrel : κ ^ 2 = 1 - u ^ 2) :
    (∫ p in SymbolLimit.unitBox,
      Real.log (1 - κ / 2 *
        (Real.cos (2 * Real.pi * p 0) + Real.cos (2 * Real.pi * p 1)))) =
      -criticalSeries u / 2 := by
  have hmul : |κ| * |κ| ≤ (1 / 2 : ℝ) * (1 / 2) :=
    mul_le_mul hκ hκ (abs_nonneg κ) (by norm_num)
  have hκsq : κ ^ 2 ≤ 1 := by
    nlinarith [sq_abs κ]
  have hu0 : 0 ≤ 1 - u ^ 2 := by rw [← hrel]; positivity
  have hu1 : 1 - u ^ 2 ≤ 1 := by rw [← hrel]; exact hκsq
  let f : ℕ → ℝ := fun n =>
    ∫ p in SymbolLimit.unitBox, normalizedLogTerm κ n p
  have hall := hasSum_integral_normalizedLogTerm hκ
  have heven : HasSum (fun k : ℕ => f (2 * k)) 0 := by
    simpa only [f, integral_normalizedLogTerm_even] using
      (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
  have hseries : Summable
      (fun k : ℕ => seriesCoeff k * (1 - u ^ 2) ^ (k + 1)) :=
    summable_criticalSeries hu0 hu1
  have hseriesScaled : HasSum
      (fun k : ℕ => -(seriesCoeff k * (1 - u ^ 2) ^ (k + 1)) / 2)
      (-criticalSeries u / 2) := by
    have h := hseries.hasSum.mul_left (-1 / 2 : ℝ)
    rw [show -criticalSeries u / 2 = (-1 / 2 : ℝ) * criticalSeries u by ring,
      criticalSeries]
    have hfun :
        (fun k : ℕ => -(seriesCoeff k * (1 - u ^ 2) ^ (k + 1)) / 2) =
          fun k : ℕ => (-1 / 2 : ℝ) *
            (seriesCoeff k * (1 - u ^ 2) ^ (k + 1)) := by
      funext k
      ring
    rw [hfun]
    exact h
  have hodd : HasSum (fun k : ℕ => f (2 * k + 1))
      (-criticalSeries u / 2) := by
    simpa only [f, integral_normalizedLogTerm_odd, hrel] using hseriesScaled
  have hsplit : HasSum
      (fun s : ℕ ⊕ ℕ => f (Equiv.natSumNatEquivNat s))
      (-criticalSeries u / 2) := by
    let g : ℕ ⊕ ℕ → ℝ :=
      Sum.elim (fun k : ℕ => f (2 * k)) (fun k : ℕ => f (2 * k + 1))
    have heven' : HasSum (g ∘ Sum.inl) 0 := by
      change HasSum (fun k : ℕ => f (2 * k)) 0
      exact heven
    have hodd' : HasSum (g ∘ Sum.inr) (-criticalSeries u / 2) := by
      change HasSum (fun k : ℕ => f (2 * k + 1)) (-criticalSeries u / 2)
      exact hodd
    have hg : HasSum g (-criticalSeries u / 2) := by
      simpa only [zero_add] using heven'.sum hodd'
    have hfun : g = fun s : ℕ ⊕ ℕ => f (Equiv.natSumNatEquivNat s) := by
      funext s
      cases s <;> rfl
    rw [← hfun]
    exact hg
  have htsum : ∑' n : ℕ, f n = -criticalSeries u / 2 := by
    calc
      ∑' n : ℕ, f n =
          ∑' s : ℕ ⊕ ℕ, f (Equiv.natSumNatEquivNat s) :=
        (Equiv.natSumNatEquivNat.tsum_eq f).symm
      _ = -criticalSeries u / 2 := hsplit.tsum_eq
  calc
    (∫ p in SymbolLimit.unitBox,
      Real.log (1 - κ / 2 *
        (Real.cos (2 * Real.pi * p 0) + Real.cos (2 * Real.pi * p 1)))) =
        ∑' n : ℕ, f n := hall.tsum_eq.symm
    _ = -criticalSeries u / 2 := htsum

theorem integralLogSymbol_eq_criticalSeries
    {t u : ℝ} (ht : |t| ≤ 1 / 8)
    (hrel : ellipticModulus t ^ 2 = 1 - u ^ 2) :
    SymbolLimit.integralLogSymbol t =
      2 * Real.log (1 + t ^ 2) - criticalSeries u / 2 := by
  have hκ : |ellipticModulus t| ≤ 1 / 2 :=
    abs_ellipticModulus_le_half ht
  let normalized : (Fin 2 → ℝ) → ℝ := fun p =>
    Real.log (1 - ellipticModulus t / 2 *
      (Real.cos (2 * Real.pi * p 0) + Real.cos (2 * Real.pi * p 1)))
  have hnormalizedPos (p : Fin 2 → ℝ) :
      0 < 1 - ellipticModulus t / 2 *
        (Real.cos (2 * Real.pi * p 0) + Real.cos (2 * Real.pi * p 1)) := by
    have harg := abs_normalizedArgument_le_half hκ p
    linarith [le_abs_self (ellipticModulus t / 2 *
      (Real.cos (2 * Real.pi * p 0) + Real.cos (2 * Real.pi * p 1)))]
  have hnormalizedContinuous : Continuous normalized := by
    dsimp [normalized]
    apply Continuous.log (by fun_prop)
    intro p
    exact (hnormalizedPos p).ne'
  have hnormalizedIntegrable :
      IntegrableOn normalized SymbolLimit.unitBox := by
    apply (ContinuousOn.integrableOn_compact
      (isCompact_Icc : IsCompact
        (Set.Icc (fun _ : Fin 2 => (0 : ℝ)) (fun _ => (1 : ℝ))))
      hnormalizedContinuous.continuousOn).mono_set
    intro p hp
    constructor
    · intro i
      exact (hp i (Set.mem_univ i)).1
    · intro i
      exact (hp i (Set.mem_univ i)).2.le
  have hconstantIntegrable : IntegrableOn
      (fun _p : Fin 2 → ℝ => 2 * Real.log (1 + t ^ 2))
      SymbolLimit.unitBox := by
    apply (ContinuousOn.integrableOn_compact
      (isCompact_Icc : IsCompact
        (Set.Icc (fun _ : Fin 2 => (0 : ℝ)) (fun _ => (1 : ℝ))))
      continuousOn_const).mono_set
    intro p hp
    constructor
    · intro i
      exact (hp i (Set.mem_univ i)).1
    · intro i
      exact (hp i (Set.mem_univ i)).2.le
  have hpoint (p : Fin 2 → ℝ) :
      Real.log (SymbolLimit.squareSymbol t (p 0) (p 1)) =
        2 * Real.log (1 + t ^ 2) + normalized p := by
    rw [squareSymbol_eq_ellipticModulus]
    rw [Real.log_mul (by positivity : (1 + t ^ 2) ^ 2 ≠ 0)
      (hnormalizedPos p).ne']
    rw [Real.log_pow]
    norm_num
    rfl
  calc
    SymbolLimit.integralLogSymbol t =
        ∫ p in SymbolLimit.unitBox,
          (2 * Real.log (1 + t ^ 2) + normalized p) := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = (∫ _p in SymbolLimit.unitBox, 2 * Real.log (1 + t ^ 2)) +
        ∫ p in SymbolLimit.unitBox, normalized p := by
      exact MeasureTheory.integral_add hconstantIntegrable hnormalizedIntegrable
    _ = 2 * Real.log (1 + t ^ 2) - criticalSeries u / 2 := by
      rw [integral_unitBox_const]
      change 2 * Real.log (1 + t ^ 2) +
          (∫ p in SymbolLimit.unitBox,
            Real.log (1 - ellipticModulus t / 2 *
              (Real.cos (2 * Real.pi * p 0) +
                Real.cos (2 * Real.pi * p 1)))) = _
      rw [integral_log_normalized_eq_criticalSeries hκ hrel]
      ring

end Submission.SymbolIntegral
