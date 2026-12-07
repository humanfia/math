import Submission.ThermodynamicLimit

open Filter
open scoped BigOperators Topology

namespace Submission.OnsagerSeries

/-!
The coefficients below are the normalized central binomial coefficients

`c n = (2n choose n) / 4^n`.

The recursive presentation makes the two Wallis bounds needed at the critical
point independent of any asymptotic estimate for factorials.
-/

noncomputable def wallisCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => wallisCoeff n * (2 * n + 1) / (2 * n + 2)

@[simp]
theorem wallisCoeff_zero : wallisCoeff 0 = 1 := rfl

@[simp]
theorem wallisCoeff_succ (n : ℕ) :
    wallisCoeff (n + 1) = wallisCoeff n * (2 * n + 1) / (2 * n + 2) := rfl

/-- The recursive coefficients are the central binomial coefficients divided
by `4 ^ n`.  This form is used when the square-lattice Fourier symbol is
expanded into closed-walk coefficients. -/
theorem wallisCoeff_eq_centralBinom (n : ℕ) :
    wallisCoeff n = (Nat.centralBinom n : ℝ) / 4 ^ n := by
  induction n with
  | zero => simp [wallisCoeff]
  | succ n ih =>
      rw [wallisCoeff_succ, ih]
      have hrec := Nat.succ_mul_centralBinom_succ n
      have hrecR : ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) =
          2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
        exact_mod_cast hrec
      norm_num only [Nat.cast_add, Nat.cast_one] at hrecR
      field_simp
      rw [pow_succ]
      linear_combination -(2 * 4 ^ n) * hrecR

theorem wallisCoeff_pos (n : ℕ) : 0 < wallisCoeff n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [wallisCoeff_succ]
      positivity

theorem wallisCoeff_sq_lower (n : ℕ) :
    1 / (4 * (n : ℝ) + 4) ≤ wallisCoeff (n + 1) ^ 2 := by
  induction n with
  | zero => norm_num [wallisCoeff]
  | succ n ih =>
      rw [wallisCoeff_succ, div_pow]
      have hn : 0 ≤ (n : ℝ) := by positivity
      norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] at ih ⊢
      calc
        1 / (4 * ((n : ℝ) + 1) + 4) ≤
            (1 / (4 * (n : ℝ) + 4)) *
              ((2 * (n : ℝ) + 3) ^ 2 / (2 * (n : ℝ) + 4) ^ 2) := by
          field_simp
          nlinarith
        _ ≤ wallisCoeff (n + 1) ^ 2 *
              ((2 * (n : ℝ) + 3) ^ 2 / (2 * (n : ℝ) + 4) ^ 2) := by
          gcongr
        _ = (wallisCoeff (n + 1) * (2 * (n + 1) + 1)) ^ 2 /
              (2 * (n + 1) + 2) ^ 2 := by
          field_simp
          ring

theorem wallisCoeff_sq_upper (n : ℕ) :
    wallisCoeff n ^ 2 ≤ 1 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => norm_num [wallisCoeff]
  | succ n ih =>
      rw [wallisCoeff_succ, div_pow]
      have hn : 0 ≤ (n : ℝ) := by positivity
      norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] at ih ⊢
      calc
        (wallisCoeff n * (2 * (n : ℝ) + 1)) ^ 2 /
            (2 * (n : ℝ) + 2) ^ 2 ≤
            (1 / (2 * (n : ℝ) + 1)) * (2 * (n : ℝ) + 1) ^ 2 /
              (2 * (n : ℝ) + 2) ^ 2 := by
          rw [mul_pow]
          gcongr
        _ ≤ 1 / (2 * ((n : ℝ) + 1) + 1) := by
          field_simp
          nlinarith

noncomputable def seriesCoeff (n : ℕ) : ℝ :=
  wallisCoeff (n + 1) ^ 2 / ((n + 1 : ℕ) : ℝ)

theorem seriesCoeff_pos (n : ℕ) : 0 < seriesCoeff n := by
  rw [seriesCoeff]
  exact div_pos (sq_pos_of_pos (wallisCoeff_pos (n + 1))) (by positivity)

theorem seriesCoeff_le (n : ℕ) :
    seriesCoeff n ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  rw [seriesCoeff]
  have h := wallisCoeff_sq_upper (n + 1)
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  calc
    wallisCoeff (n + 1) ^ 2 / ((n + 1 : ℕ) : ℝ) ≤
        (1 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) /
          ((n + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right h hn.le
    _ ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      field_simp
      linarith

theorem summable_seriesCoeff : Summable seriesCoeff := by
  apply Summable.of_nonneg_of_le
      (fun n => (seriesCoeff_pos n).le) (fun n => seriesCoeff_le n)
  have hbase : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by
    simpa only [one_div] using
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))
  have hshift := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2 hbase
  simpa only [Nat.cast_add, Nat.cast_one] using hshift

noncomputable def criticalPowerSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ seriesCoeff

theorem seriesCoeff_le_one (n : ℕ) : seriesCoeff n ≤ 1 := by
  exact (seriesCoeff_le n).trans (by
    have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    rw [div_le_one (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hn))]
    nlinarith [sq_nonneg (((n + 1 : ℕ) : ℝ) - 1)])

theorem one_le_criticalPowerSeries_radius :
    (1 : ENNReal) ≤ criticalPowerSeries.radius := by
  apply criticalPowerSeries.le_radius_of_bound 1
  intro n
  rw [criticalPowerSeries, FormalMultilinearSeries.ofScalars_norm]
  simp only [NNReal.coe_one, one_pow, mul_one, Real.norm_eq_abs,
    abs_of_pos (seriesCoeff_pos n)]
  exact seriesCoeff_le_one n

theorem criticalPowerSeries_sum (z : ℝ) :
    z * criticalPowerSeries.sum z =
      ∑' n : ℕ, seriesCoeff n * z ^ (n + 1) := by
  rw [FormalMultilinearSeries.sum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff]
  simp [criticalPowerSeries, FormalMultilinearSeries.coeff_ofScalars,
    Finset.prod_const, pow_succ]
  ring

theorem analyticAt_criticalPowerSeries_sum {z : ℝ} (hz : |z| < 1) :
    AnalyticAt ℝ criticalPowerSeries.sum z := by
  have hrpos : 0 < criticalPowerSeries.radius :=
    zero_lt_one.trans_le one_le_criticalPowerSeries_radius
  have hp := criticalPowerSeries.hasFPowerSeriesOnBall hrpos
  have hpOne := hp.mono (by norm_num : (0 : ENNReal) < 1)
    one_le_criticalPowerSeries_radius
  apply hpOne.analyticAt_of_mem
  simpa [Metric.mem_eball, edist_dist, Real.dist_eq] using hz

/-- The singular part of Onsager's free energy in the self-dual coordinate.
The physical coordinate has `κ² = 1 - u²`. -/
noncomputable def criticalSeries (u : ℝ) : ℝ :=
  ∑' n : ℕ, seriesCoeff n * (1 - u ^ 2) ^ (n + 1)

theorem continuousOn_criticalSeries :
    ContinuousOn criticalSeries (Set.Icc (-1 : ℝ) 1) := by
  change ContinuousOn
    (fun u : ℝ => ∑' n : ℕ, seriesCoeff n * (1 - u ^ 2) ^ (n + 1))
    (Set.Icc (-1 : ℝ) 1)
  apply continuousOn_tsum
  · intro n
    fun_prop
  · exact summable_seriesCoeff
  · intro n u hu
    rcases hu with ⟨huL, huU⟩
    have huSq : u ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ u + 1) (by linarith : 0 ≤ 1 - u)]
    have hbase0 : 0 ≤ 1 - u ^ 2 := by linarith
    have hbase1 : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (seriesCoeff_pos n),
      abs_of_nonneg (pow_nonneg hbase0 (n + 1))]
    exact mul_le_of_le_one_right (seriesCoeff_pos n).le
      (pow_le_one₀ hbase0 hbase1)

theorem continuousAt_criticalSeries_zero : ContinuousAt criticalSeries 0 := by
  exact ContinuousOn.continuousAt continuousOn_criticalSeries
    (Filter.mem_of_superset (Ioo_mem_nhds (by norm_num) (by norm_num))
      Set.Ioo_subset_Icc_self)

theorem one_sub_one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (m : ℕ) : 1 - (1 - x) ^ m ≤ m * x := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hbase0 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      have hbase1 : 1 - x ≤ 1 := by linarith
      have hpow0 : 0 ≤ (1 - x) ^ m := pow_nonneg hbase0 m
      have hpow1 : (1 - x) ^ m ≤ 1 := pow_le_one₀ hbase0 hbase1
      rw [pow_succ]
      calc
        1 - (1 - x) ^ m * (1 - x) =
            (1 - (1 - x) ^ m) + (1 - x) ^ m * x := by ring
        _ ≤ m * x + 1 * x := by
          exact add_le_add ih (mul_le_mul_of_nonneg_right hpow1 hx0)
        _ = (m + 1 : ℕ) * x := by
          norm_num [Nat.cast_add, Nat.cast_one]
          ring

noncomputable def derivativeBound (n : ℕ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹

theorem summable_derivativeBound : Summable derivativeBound := by
  have hbase : Summable (fun n : ℕ => (((n : ℝ) ^ (3 / 2 : ℝ)))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hshift := (summable_nat_add_iff
    (f := fun n : ℕ => (((n : ℝ) ^ (3 / 2 : ℝ)))⁻¹) 1).2 hbase
  apply hshift.congr
  intro n
  rw [derivativeBound, Real.sqrt_eq_rpow]
  simp only [Nat.cast_add, Nat.cast_one]
  congr 1
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add (by positivity : 0 < (n : ℝ) + 1), Real.rpow_one]

theorem seriesCoeff_mul_sqrt_le_derivativeBound (n : ℕ) :
    seriesCoeff n * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ derivativeBound n := by
  have hm : 0 < (((n + 1 : ℕ) : ℝ)) := by positivity
  have hsqrt : 0 < Real.sqrt (((n + 1 : ℕ) : ℝ)) := Real.sqrt_pos.2 hm
  calc
    seriesCoeff n * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        (1 / (((n + 1 : ℕ) : ℝ)) ^ 2) *
          Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      exact mul_le_mul_of_nonneg_right (seriesCoeff_le n) hsqrt.le
    _ = derivativeBound n := by
      rw [derivativeBound]
      field_simp
      rw [Real.sq_sqrt hm.le]

noncomputable def criticalDifferenceTerm (u : ℝ) (n : ℕ) : ℝ :=
  seriesCoeff n * (1 - (1 - u ^ 2) ^ (n + 1)) / u

theorem criticalDifferenceTerm_eq (n : ℕ) {u : ℝ} (hu : u ≠ 0) :
    criticalDifferenceTerm u n = seriesCoeff n * u *
      ∑ j ∈ Finset.range (n + 1), (1 - u ^ 2) ^ j := by
  have hgeom :
      (∑ j ∈ Finset.range (n + 1), (1 - u ^ 2) ^ j) * u ^ 2 =
        1 - (1 - u ^ 2) ^ (n + 1) := by
    convert geom_sum_mul_neg (1 - u ^ 2) (n + 1) using 1
    all_goals ring
  rw [criticalDifferenceTerm, div_eq_iff hu]
  rw [← hgeom]
  ring

theorem tendsto_criticalDifferenceTerm (n : ℕ) :
    Tendsto (fun u : ℝ => criticalDifferenceTerm u n) (𝓝[≠] 0) (𝓝 0) := by
  have hcont : ContinuousAt
      (fun u : ℝ => seriesCoeff n * u *
        ∑ j ∈ Finset.range (n + 1), (1 - u ^ 2) ^ j) 0 := by
    fun_prop
  have htendsto : Tendsto
      (fun u : ℝ => seriesCoeff n * u *
        ∑ j ∈ Finset.range (n + 1), (1 - u ^ 2) ^ j)
      (𝓝[≠] 0) (𝓝 0) := by
    have hle : (𝓝[≠] (0 : ℝ)) ≤ 𝓝 0 := nhdsWithin_le_nhds
    simpa using hcont.tendsto.mono_left hle
  apply htendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (criticalDifferenceTerm_eq n (by simpa using hu)).symm

theorem norm_criticalDifferenceTerm_le (n : ℕ) {u : ℝ}
    (hu : |u| ≤ 1) (hu0 : u ≠ 0) :
    ‖criticalDifferenceTerm u n‖ ≤ derivativeBound n := by
  have huBounds := abs_le.mp hu
  have huSq : u ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ u + 1) (by linarith : 0 ≤ 1 - u)]
  have hbase0 : 0 ≤ 1 - u ^ 2 := by linarith
  have hbase1 : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
  let y : ℝ := 1 - (1 - u ^ 2) ^ (n + 1)
  have hy0 : 0 ≤ y := by
    dsimp [y]
    exact sub_nonneg.mpr (pow_le_one₀ hbase0 hbase1)
  have hy1 : y ≤ 1 := by
    dsimp [y]
    nlinarith [pow_nonneg hbase0 (n + 1)]
  have hyMul : y ≤ ((n + 1 : ℕ) : ℝ) * u ^ 2 := by
    dsimp [y]
    simpa only [Nat.cast_add, Nat.cast_one] using
      one_sub_one_sub_pow_le_mul (sq_nonneg u) huSq (n + 1)
  have hySq : y ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * u ^ 2 := by
    nlinarith [mul_le_mul hyMul hy1 hy0
      (mul_nonneg (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)) (sq_nonneg u))]
  have hm : 0 ≤ (((n + 1 : ℕ) : ℝ)) := by positivity
  have hySqrt : y ≤ Real.sqrt (((n + 1 : ℕ) : ℝ)) * |u| := by
    have hsqrt := Real.sq_sqrt hm
    have habsSq : |u| ^ 2 = u ^ 2 := sq_abs u
    have hright : 0 ≤ Real.sqrt (((n + 1 : ℕ) : ℝ)) * |u| :=
      mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg u)
    nlinarith
  rw [criticalDifferenceTerm, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (seriesCoeff_pos n), abs_of_nonneg hy0]
  change seriesCoeff n * y / |u| ≤ derivativeBound n
  calc
    seriesCoeff n * y / |u| ≤
        seriesCoeff n * (Real.sqrt (((n + 1 : ℕ) : ℝ)) * |u|) / |u| := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hySqrt (seriesCoeff_pos n).le) (abs_nonneg u)
    _ = seriesCoeff n * Real.sqrt (((n + 1 : ℕ) : ℝ)) := by
      field_simp [abs_ne_zero.mpr hu0]
    _ ≤ derivativeBound n := seriesCoeff_mul_sqrt_le_derivativeBound n

theorem tendsto_tsum_criticalDifferenceTerm :
    Tendsto (fun u : ℝ => ∑' n : ℕ, criticalDifferenceTerm u n)
      (𝓝[≠] 0) (𝓝 0) := by
  have hbound : ∀ᶠ u in 𝓝[≠] (0 : ℝ),
      ∀ n : ℕ, ‖criticalDifferenceTerm u n‖ ≤ derivativeBound n := by
    have hball : ∀ᶠ u in 𝓝[≠] (0 : ℝ), u ∈ Metric.ball (0 : ℝ) 1 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    filter_upwards [hball, self_mem_nhdsWithin] with u huBall hu0
    intro n
    apply norm_criticalDifferenceTerm_le n
    · exact (abs_lt.mp (by simpa [Real.dist_eq] using huBall)).2.le
    · simpa using hu0
  simpa using tendsto_tsum_of_dominated_convergence
    summable_derivativeBound tendsto_criticalDifferenceTerm hbound

theorem criticalSeries_eq_powerSeries (u : ℝ) :
    criticalSeries u =
      (1 - u ^ 2) * criticalPowerSeries.sum (1 - u ^ 2) := by
  rw [criticalSeries, criticalPowerSeries_sum]

theorem analyticAt_criticalSeries {u : ℝ} (hu : |1 - u ^ 2| < 1) :
    AnalyticAt ℝ criticalSeries u := by
  have hinner : AnalyticAt ℝ (fun v : ℝ => 1 - v ^ 2) u := by fun_prop
  have hsum : AnalyticAt ℝ
      (fun v : ℝ => criticalPowerSeries.sum (1 - v ^ 2)) u := by
    simpa only [Function.comp_def] using
      AnalyticAt.comp (g := criticalPowerSeries.sum)
        (f := fun v : ℝ => 1 - v ^ 2) (x := u)
        (analyticAt_criticalPowerSeries_sum hu) hinner
  have hproduct : AnalyticAt ℝ
      (fun v : ℝ => (1 - v ^ 2) * criticalPowerSeries.sum (1 - v ^ 2)) u :=
    hinner.mul hsum
  apply hproduct.congr
  exact Filter.Eventually.of_forall fun v => (criticalSeries_eq_powerSeries v).symm

theorem summable_criticalSeries {u : ℝ} (hu0 : 0 ≤ 1 - u ^ 2)
    (hu1 : 1 - u ^ 2 ≤ 1) :
    Summable (fun n : ℕ => seriesCoeff n * (1 - u ^ 2) ^ (n + 1)) := by
  apply Summable.of_nonneg_of_le
  · intro n
    exact mul_nonneg (seriesCoeff_pos n).le (pow_nonneg hu0 _)
  · intro n
    exact mul_le_of_le_one_right (seriesCoeff_pos n).le
      (pow_le_one₀ hu0 hu1)
  · exact summable_seriesCoeff

@[simp]
theorem criticalSeries_neg (u : ℝ) : criticalSeries (-u) = criticalSeries u := by
  simp [criticalSeries]

theorem criticalSeries_zero :
    criticalSeries 0 = ∑' n : ℕ, seriesCoeff n := by
  simp [criticalSeries]

theorem criticalSeries_zero_sub {u : ℝ} (hu : |u| ≤ 1) :
    criticalSeries 0 - criticalSeries u =
      ∑' n : ℕ, seriesCoeff n * (1 - (1 - u ^ 2) ^ (n + 1)) := by
  have hu2 : u ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg u, (abs_le.mp (hu.trans (by norm_num : (1 : ℝ) ≤ 1))).1,
      (abs_le.mp (hu.trans (by norm_num : (1 : ℝ) ≤ 1))).2]
  have hbase : Summable (fun n : ℕ => seriesCoeff n * (1 : ℝ) ^ (n + 1)) := by
    simpa using summable_seriesCoeff
  have huSeries :
      Summable (fun n : ℕ => seriesCoeff n * (1 - u ^ 2) ^ (n + 1)) :=
    summable_criticalSeries (by nlinarith) (by nlinarith)
  rw [criticalSeries_zero, criticalSeries]
  rw [← summable_seriesCoeff.tsum_sub huSeries]
  apply tsum_congr
  intro n
  ring

theorem hasDerivAt_criticalSeries_zero : HasDerivAt criticalSeries 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have heq : ∀ᶠ u in 𝓝[≠] (0 : ℝ),
      slope criticalSeries 0 u =
        -(∑' n : ℕ, criticalDifferenceTerm u n) := by
    have hball : ∀ᶠ u in 𝓝[≠] (0 : ℝ), u ∈ Metric.ball (0 : ℝ) 1 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    filter_upwards [hball, self_mem_nhdsWithin] with u huBall hu0
    have huAbs : |u| ≤ 1 :=
      (abs_lt.mp (by simpa [Real.dist_eq] using huBall)).2.le
    have hu0' : u ≠ 0 := by simpa using hu0
    have hsum := criticalSeries_zero_sub huAbs
    rw [slope_def_field]
    simp only [sub_zero, div_eq_inv_mul]
    rw [show criticalSeries u - criticalSeries 0 =
        -(criticalSeries 0 - criticalSeries u) by ring,
      hsum, mul_neg, ← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro n
    rw [criticalDifferenceTerm, div_eq_mul_inv]
    ring
  have heq' :
      (fun u : ℝ => -(∑' n : ℕ, criticalDifferenceTerm u n)) =ᶠ[𝓝[≠] 0]
        slope criticalSeries 0 := by
    filter_upwards [heq] with u hu
    exact hu.symm
  simpa only [neg_zero] using
    tendsto_tsum_criticalDifferenceTerm.neg.congr' heq'

noncomputable def finiteSlope (N : ℕ) (u : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, seriesCoeff n *
    ∑ j ∈ Finset.range (n + 1), (1 - u ^ 2) ^ j

theorem continuous_finiteSlope (N : ℕ) : Continuous (finiteSlope N) := by
  unfold finiteSlope
  fun_prop

theorem finiteSlope_zero (N : ℕ) :
    finiteSlope N 0 = ∑ n ∈ Finset.range N, wallisCoeff (n + 1) ^ 2 := by
  unfold finiteSlope seriesCoeff
  apply Finset.sum_congr rfl
  intro n _
  simp [Nat.cast_add]
  field_simp

theorem finiteSlope_eq (N : ℕ) {u : ℝ} (hu : u ≠ 0) :
    finiteSlope N u =
      ∑ n ∈ Finset.range N,
        seriesCoeff n * (1 - (1 - u ^ 2) ^ (n + 1)) / u ^ 2 := by
  unfold finiteSlope
  apply Finset.sum_congr rfl
  intro n _
  have hgeom :
      (∑ j ∈ Finset.range (n + 1), (1 - u ^ 2) ^ j) * u ^ 2 =
        1 - (1 - u ^ 2) ^ (n + 1) := by
    convert geom_sum_mul_neg (1 - u ^ 2) (n + 1) using 1
    all_goals ring
  rw [eq_div_iff (pow_ne_zero 2 hu)]
  calc
    (seriesCoeff n * ∑ j ∈ Finset.range (n + 1), (1 - u ^ 2) ^ j) * u ^ 2 =
        seriesCoeff n *
          ((∑ j ∈ Finset.range (n + 1), (1 - u ^ 2) ^ j) * u ^ 2) := by ring
    _ = seriesCoeff n * (1 - (1 - u ^ 2) ^ (n + 1)) := by rw [hgeom]

theorem finiteSlope_le_differenceQuotient (N : ℕ) {u : ℝ}
    (hu : |u| ≤ 1) (hu0 : u ≠ 0) :
    finiteSlope N u ≤ (criticalSeries 0 - criticalSeries u) / u ^ 2 := by
  have huBounds := abs_le.mp hu
  have hu2 : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
  have hnonneg : ∀ n : ℕ,
      0 ≤ seriesCoeff n * (1 - (1 - u ^ 2) ^ (n + 1)) / u ^ 2 := by
    intro n
    have hpow : (1 - u ^ 2) ^ (n + 1) ≤ 1 :=
      pow_le_one₀ (by nlinarith) (by nlinarith)
    exact div_nonneg
      (mul_nonneg (seriesCoeff_pos n).le (sub_nonneg.mpr hpow)) (sq_nonneg u)
  have hsum : Summable (fun n : ℕ =>
      seriesCoeff n * (1 - (1 - u ^ 2) ^ (n + 1)) / u ^ 2) := by
    apply Summable.of_nonneg_of_le hnonneg
    · intro n
      have hpow : (1 - u ^ 2) ^ (n + 1) ≤ 1 :=
        pow_le_one₀ (by nlinarith) (by nlinarith)
      have hden : 0 < u ^ 2 := sq_pos_of_ne_zero hu0
      have hnum : 1 - (1 - u ^ 2) ^ (n + 1) ≤ 1 := by
        nlinarith [pow_nonneg (by nlinarith : 0 ≤ 1 - u ^ 2) (n + 1)]
      calc
        seriesCoeff n * (1 - (1 - u ^ 2) ^ (n + 1)) / u ^ 2 ≤
            seriesCoeff n * 1 / u ^ 2 := by
          gcongr
          exact (seriesCoeff_pos n).le
        _ = (1 / u ^ 2) * seriesCoeff n := by ring
    · exact summable_seriesCoeff.mul_left (1 / u ^ 2)
  rw [finiteSlope_eq N hu0, criticalSeries_zero_sub hu, ← tsum_div_const]
  exact Summable.sum_le_tsum (Finset.range N) (fun n _ => hnonneg n) hsum

theorem not_summable_wallisCoeff_sq :
    ¬ Summable (fun n : ℕ => wallisCoeff (n + 1) ^ 2) := by
  intro h
  have hlower : Summable (fun n : ℕ => 1 / (4 * ((n : ℝ) + 1))) := by
    apply Summable.of_nonneg_of_le
    · intro n
      positivity
    · intro n
      convert wallisCoeff_sq_lower n using 1
      all_goals ring
    · exact h
  have hscaled : Summable (fun n : ℕ => 4 * (1 / (4 * ((n : ℝ) + 1)))) :=
    hlower.mul_left 4
  have hharmonic : Summable (fun n : ℕ => 1 / (((n : ℝ) + 1))) := by
    apply hscaled.congr
    intro n
    field_simp
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff 1).1 (by simpa using hharmonic))

theorem tendsto_partialSum_wallisCoeff_sq :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, wallisCoeff (n + 1) ^ 2)
      atTop atTop := by
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg]
  · exact not_summable_wallisCoeff_sq
  · intro n
    positivity

theorem tendsto_differenceQuotient_atTop :
    Tendsto (fun u : ℝ => (criticalSeries 0 - criticalSeries u) / u ^ 2)
      (𝓝[Set.compl {0}] 0) atTop := by
  rw [tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ :=
    (tendsto_partialSum_wallisCoeff_sq.eventually (eventually_gt_atTop b)).exists
  have hlim : Tendsto (finiteSlope N) (𝓝 0) (𝓝 (finiteSlope N 0)) :=
    (continuous_finiteSlope N).continuousAt
  have hev : ∀ᶠ u in 𝓝 0, b ≤ finiteSlope N u := by
    apply hlim.eventually
    rw [finiteSlope_zero]
    exact Ici_mem_nhds hN
  have hev' : ∀ᶠ u in 𝓝[Set.compl {0}] 0, b ≤ finiteSlope N u :=
    hev.filter_mono inf_le_left
  have hball : ∀ᶠ u in 𝓝[Set.compl {0}] 0, u ∈ Metric.ball (0 : ℝ) 1 :=
    Filter.Eventually.filter_mono inf_le_left
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  filter_upwards [hev', hball,
    self_mem_nhdsWithin] with u hub huBall hu0
  have hu0' : u ≠ 0 := by
    intro h
    subst u
    exact hu0 (by simp)
  have huAbs : |u| ≤ 1 := by
    have huLt : |u| < 1 := by
      simpa [Metric.mem_ball, Real.dist_eq] using huBall
    exact huLt.le
  exact hub.trans (finiteSlope_le_differenceQuotient N
    huAbs hu0')

/-- An even analytic germ differs from its value at the origin by at most a
quadratic term.  Averaging the order-two power-series remainders at `u` and
`-u` cancels the (a priori unknown) linear coefficient. -/
theorem analyticAt_even_quadratic_bound {f : ℝ → ℝ}
    (heven : ∀ u : ℝ, f (-u) = f u) (hf : AnalyticAt ℝ f 0) :
    ∃ C : ℝ, ∀ᶠ u in 𝓝 0, |f u - f 0| ≤ C * u ^ 2 := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨C, hC⟩ := (hp.isBigO_sub_partialSum_pow 2).bound
  have hneg : Tendsto (Neg.neg : ℝ → ℝ) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, neg_zero] using
      (continuousAt_neg : ContinuousAt (Neg.neg : ℝ → ℝ) 0)
  have hCneg := hneg.eventually hC
  refine ⟨C, ?_⟩
  filter_upwards [hC, hCneg] with u hu hnu
  have hp0 : p.coeff 0 = f 0 := by
    simpa using hp.coeff_zero (fun i => Fin.elim0 i)
  have hpartial :
      p.partialSum 2 u + p.partialSum 2 (-u) = 2 * f 0 := by
    simp only [FormalMultilinearSeries.partialSum]
    norm_num [Finset.sum_range_succ]
    rw [hp0]
    ring
  have hdecomp :
      (f u - p.partialSum 2 u) + (f (-u) - p.partialSum 2 (-u)) =
        2 * (f u - f 0) := by
    rw [heven]
    linarith
  have htriangle := abs_add_le (f u - p.partialSum 2 u)
    (f (-u) - p.partialSum 2 (-u))
  rw [hdecomp, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htriangle
  have hu' : |f u - p.partialSum 2 u| ≤ C * u ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using hu
  have hnu' : |f (-u) - p.partialSum 2 (-u)| ≤ C * u ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using hnu
  nlinarith [abs_nonneg (f u - p.partialSum 2 u),
    hu', hnu',
    abs_nonneg (f (-u) - p.partialSum 2 (-u))]

/-- An analytic germ with zero derivative differs from its value at the origin
by at most a quadratic term. -/
theorem analyticAt_quadratic_bound_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hderiv : HasDerivAt f 0 0) :
    ∃ C : ℝ, ∀ᶠ u in 𝓝 0, |f u - f 0| ≤ C * u ^ 2 := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨C, hC⟩ := (hp.isBigO_sub_partialSum_pow 2).bound
  have hp0 : p.coeff 0 = f 0 := by
    simpa using hp.coeff_zero (fun i => Fin.elim0 i)
  have hp1 : p.coeff 1 = 0 := by
    have hcoeff := hp.deriv.symm.trans hderiv.deriv
    rw [FormalMultilinearSeries.coeff]
    convert hcoeff using 1
    simp
  have hpartial (u : ℝ) : p.partialSum 2 u = f 0 := by
    simp only [FormalMultilinearSeries.partialSum]
    norm_num [Finset.sum_range_succ]
    rw [hp0, hp1]
    simp
  refine ⟨C, ?_⟩
  filter_upwards [hC] with u hu
  simpa [hpartial, Real.norm_eq_abs, sq_abs] using hu

theorem not_analyticAt_criticalSeries : ¬ AnalyticAt ℝ criticalSeries 0 := by
  intro hanalytic
  obtain ⟨C, hC⟩ := analyticAt_even_quadratic_bound criticalSeries_neg hanalytic
  have hlarge : ∀ᶠ u in 𝓝[Set.compl {0}] 0,
      C + 1 ≤ (criticalSeries 0 - criticalSeries u) / u ^ 2 :=
    tendsto_differenceQuotient_atTop.eventually (eventually_ge_atTop (C + 1))
  have hC' : ∀ᶠ u in 𝓝[Set.compl {0}] 0,
      |criticalSeries u - criticalSeries 0| ≤ C * u ^ 2 :=
    hC.filter_mono inf_le_left
  have hsub : Set.Ioi (0 : ℝ) ⊆ Set.compl {0} := by
    intro u hu
    change u ≠ 0
    exact ne_of_gt hu
  have hlarge' : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      C + 1 ≤ (criticalSeries 0 - criticalSeries u) / u ^ 2 :=
    hlarge.filter_mono (nhdsWithin_mono 0 hsub)
  have hC'' : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      |criticalSeries u - criticalSeries 0| ≤ C * u ^ 2 :=
    hC'.filter_mono (nhdsWithin_mono 0 hsub)
  have hfalse : ∀ᶠ u in 𝓝[>] (0 : ℝ), False := by
    have hboth := hlarge'.and hC''
    filter_upwards [hboth, self_mem_nhdsWithin] with u hu huPos
    rcases hu with ⟨hu, hbound⟩
    have hu2 : 0 < u ^ 2 := sq_pos_of_pos huPos
    have hupper : (criticalSeries 0 - criticalSeries u) / u ^ 2 ≤ C := by
      rw [div_le_iff₀ hu2]
      calc
        criticalSeries 0 - criticalSeries u ≤
            |criticalSeries 0 - criticalSeries u| := le_abs_self _
        _ = |criticalSeries u - criticalSeries 0| := abs_sub_comm _ _
        _ ≤ C * u ^ 2 := hbound
    linarith
  rcases hfalse.exists with ⟨u, hu⟩
  exact hu.elim

end Submission.OnsagerSeries
