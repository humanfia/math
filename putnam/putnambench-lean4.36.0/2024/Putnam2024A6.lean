import Mathlib

open scoped Real
open scoped Topology

private noncomputable def putnam_2024_a6_generatingFunction (x : ℝ) : ℝ :=
  (1 - 3 * x - √(1 - 14 * x + 9 * x ^ 2)) / 4

private noncomputable def putnam_2024_a6_moment (k : ℕ) : ℝ :=
  iteratedDeriv (k + 1) putnam_2024_a6_generatingFunction 0 / (k + 1).factorial

noncomputable abbrev putnam_2024_a6_solution : ℕ → ℝ :=
  fun n => 10 ^ (n * (n - 1) / 2 : ℕ)

private noncomputable def putnam_2024_a6_momentSeries : PowerSeries ℝ :=
  PowerSeries.mk putnam_2024_a6_moment

private noncomputable def putnam_2024_a6_seriesShift (φ : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => PowerSeries.coeff (k + 1) φ

private theorem putnam_2024_a6_seriesShift_add (φ ψ : PowerSeries ℝ) :
    putnam_2024_a6_seriesShift (φ + ψ) =
      putnam_2024_a6_seriesShift φ + putnam_2024_a6_seriesShift ψ := by
  ext k
  simp [putnam_2024_a6_seriesShift]

private theorem putnam_2024_a6_seriesShift_smul (a : ℝ) (φ : PowerSeries ℝ) :
    putnam_2024_a6_seriesShift (a • φ) =
      a • putnam_2024_a6_seriesShift φ := by
  ext k
  simp [putnam_2024_a6_seriesShift]

private noncomputable def putnam_2024_a6_shiftSeries (m : ℕ → ℝ) (i : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => m (i + k)

private noncomputable def putnam_2024_a6_shiftLinear (m : ℕ → ℝ) (i : ℕ) :
    ℝ →ₗ[ℝ] PowerSeries ℝ where
  toFun a := a • putnam_2024_a6_shiftSeries m i
  map_add' a b := by
    simp [add_smul]
  map_smul' a b := by
    simp [mul_smul]

private noncomputable def putnam_2024_a6_pairSeries (m : ℕ → ℝ) :
    Polynomial ℝ →ₗ[ℝ] PowerSeries ℝ :=
  Polynomial.lsum (fun i => putnam_2024_a6_shiftLinear m i)

private theorem putnam_2024_a6_pairSeries_monomial (m : ℕ → ℝ) (i : ℕ) (a : ℝ) :
    putnam_2024_a6_pairSeries m (Polynomial.monomial i a) =
      a • putnam_2024_a6_shiftSeries m i := by
  simp [putnam_2024_a6_pairSeries, putnam_2024_a6_shiftLinear]

private theorem putnam_2024_a6_pairSeries_X_mul (m : ℕ → ℝ) (p : Polynomial ℝ) :
    putnam_2024_a6_pairSeries m (Polynomial.X * p) =
      putnam_2024_a6_seriesShift (putnam_2024_a6_pairSeries m p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      calc
        putnam_2024_a6_pairSeries m (Polynomial.X * (p + q))
            = putnam_2024_a6_pairSeries m (Polynomial.X * p) +
                putnam_2024_a6_pairSeries m (Polynomial.X * q) := by
              rw [mul_add, map_add]
        _ = putnam_2024_a6_seriesShift (putnam_2024_a6_pairSeries m p) +
              putnam_2024_a6_seriesShift (putnam_2024_a6_pairSeries m q) := by
              rw [hp, hq]
        _ = putnam_2024_a6_seriesShift
              (putnam_2024_a6_pairSeries m p + putnam_2024_a6_pairSeries m q) := by
              rw [putnam_2024_a6_seriesShift_add]
        _ = putnam_2024_a6_seriesShift (putnam_2024_a6_pairSeries m (p + q)) := by
              rw [map_add]
  | monomial i a =>
      ext k
      rw [Polynomial.X_mul_monomial, putnam_2024_a6_pairSeries_monomial,
        putnam_2024_a6_pairSeries_monomial]
      have hidx : i + 1 + k = i + (k + 1) := by omega
      simp only [putnam_2024_a6_seriesShift, putnam_2024_a6_shiftSeries,
        PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul]
      rw [hidx]

private noncomputable def putnam_2024_a6_orthPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X - Polynomial.C 5
  | n + 2 =>
      (Polynomial.X - Polynomial.C 7) * putnam_2024_a6_orthPoly (n + 1) -
        Polynomial.C 10 * putnam_2024_a6_orthPoly n

private theorem putnam_2024_a6_sqrt_analytic :
    AnalyticAt ℝ (fun x : ℝ => √(1 - 14 * x + 9 * x ^ 2)) 0 := by
  have hpow : AnalyticAt ℝ (fun y : ℝ => (1 + y) ^ ((1 : ℝ) / 2)) 0 := by
    exact ⟨_, Real.one_add_rpow_hasFPowerSeriesAt_zero⟩
  have hinner : AnalyticAt ℝ (fun x : ℝ => -14 * x + 9 * x ^ 2) 0 := by
    fun_prop
  have hcomp : AnalyticAt ℝ ((fun y : ℝ => (1 + y) ^ ((1 : ℝ) / 2)) ∘
      (fun x : ℝ => -14 * x + 9 * x ^ 2)) 0 :=
    hpow.comp_of_eq hinner (by norm_num)
  change AnalyticAt ℝ (fun x : ℝ => (1 + (-14 * x + 9 * x ^ 2)) ^ ((1 : ℝ) / 2)) 0
    at hcomp
  refine hcomp.congr ?_
  filter_upwards [] with x
  rw [Real.sqrt_eq_rpow]
  ring_nf

private theorem putnam_2024_a6_generatingFunction_analytic :
    AnalyticAt ℝ putnam_2024_a6_generatingFunction 0 := by
  unfold putnam_2024_a6_generatingFunction
  have hlin : AnalyticAt ℝ (fun x : ℝ => 3 * x) 0 := by
    fun_prop
  have hnum : AnalyticAt ℝ
      (fun x : ℝ => 1 - 3 * x - √(1 - 14 * x + 9 * x ^ 2)) 0 :=
    (analyticAt_const.sub hlin).sub putnam_2024_a6_sqrt_analytic
  exact hnum.div analyticAt_const (by norm_num)

private theorem putnam_2024_a6_generatingFunction_zero :
    putnam_2024_a6_generatingFunction 0 = 0 := by
  norm_num [putnam_2024_a6_generatingFunction]

private theorem putnam_2024_a6_generatingFunction_quadratic :
    putnam_2024_a6_generatingFunction =ᶠ[𝓝 0]
      (fun x : ℝ =>
        x + (3 * x * putnam_2024_a6_generatingFunction x +
          2 * (putnam_2024_a6_generatingFunction x *
            putnam_2024_a6_generatingFunction x))) := by
  have hcont : ContinuousAt (fun x : ℝ => 1 - 14 * x + 9 * x ^ 2) 0 := by
    fun_prop
  have hzero : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0 := continuousAt_const
  have hpos : ∀ᶠ x in 𝓝 0, (0 : ℝ) < 1 - 14 * x + 9 * x ^ 2 :=
    hzero.eventually_lt hcont (by norm_num)
  filter_upwards [hpos] with x hx
  unfold putnam_2024_a6_generatingFunction
  have hsq : (√(1 - 14 * x + 9 * x ^ 2)) ^ 2 = 1 - 14 * x + 9 * x ^ 2 :=
    Real.sq_sqrt hx.le
  nlinarith [hsq]

private theorem putnam_2024_a6_iteratedDeriv_three_mul_id (r : ℕ) :
    iteratedDeriv r (fun x : ℝ => 3 * x) 0 = if r = 1 then 3 else 0 := by
  have hid : ContDiffAt ℝ r (fun x : ℝ => x) 0 := by
    fun_prop
  rw [iteratedDeriv_const_mul 3 hid]
  simp [iteratedDeriv_fun_id_zero]

private theorem putnam_2024_a6_generatingFunction_deriv_one :
    iteratedDeriv 1 putnam_2024_a6_generatingFunction 0 = 1 := by
  have h := Filter.EventuallyEq.iteratedDeriv_eq 1
    putnam_2024_a6_generatingFunction_quadratic
  rw [h]
  have hId : ContDiffAt ℝ (1 : ℕ) (fun x : ℝ => x) 0 := by
    fun_prop
  have h3x : ContDiffAt ℝ (1 : ℕ) (fun x : ℝ => 3 * x) 0 := by
    fun_prop
  have h2 : ContDiffAt ℝ (1 : ℕ) (fun _ : ℝ => (2 : ℝ)) 0 := contDiffAt_const
  have hF : ContDiffAt ℝ (1 : ℕ) putnam_2024_a6_generatingFunction 0 :=
    putnam_2024_a6_generatingFunction_analytic.contDiffAt
  have hFF : ContDiffAt ℝ (1 : ℕ)
      (fun x : ℝ =>
        putnam_2024_a6_generatingFunction x * putnam_2024_a6_generatingFunction x) 0 :=
    hF.mul hF
  have h3xF : ContDiffAt ℝ (1 : ℕ)
      (fun x : ℝ => (3 * x) * putnam_2024_a6_generatingFunction x) 0 :=
    h3x.mul hF
  have h2FF : ContDiffAt ℝ (1 : ℕ)
      (fun x : ℝ =>
        (2 : ℝ) * (putnam_2024_a6_generatingFunction x *
          putnam_2024_a6_generatingFunction x)) 0 :=
    h2.mul hFF
  rw [iteratedDeriv_fun_add hId (h3xF.add h2FF)]
  rw [iteratedDeriv_fun_add h3xF h2FF]
  rw [iteratedDeriv_fun_mul h3x hF]
  rw [iteratedDeriv_fun_mul h2 hFF]
  have hFFder : iteratedDeriv 1
      (fun x : ℝ =>
        putnam_2024_a6_generatingFunction x * putnam_2024_a6_generatingFunction x) 0 = 0 := by
    rw [iteratedDeriv_fun_mul hF hF]
    norm_num [Finset.sum_range_succ, putnam_2024_a6_generatingFunction_zero]
  norm_num [Finset.sum_range_succ, iteratedDeriv_fun_id_zero, hFFder,
    putnam_2024_a6_generatingFunction_zero]

private theorem putnam_2024_a6_generatingFunction_deriv_recurrence (k : ℕ) :
    iteratedDeriv (k + 2) putnam_2024_a6_generatingFunction 0 =
      3 * ((k + 2 : ℕ) : ℝ) *
          iteratedDeriv (k + 1) putnam_2024_a6_generatingFunction 0 +
        2 * ∑ i ∈ Finset.range (k + 3),
          ((k + 2).choose i : ℝ) *
            iteratedDeriv i putnam_2024_a6_generatingFunction 0 *
            iteratedDeriv (k + 2 - i) putnam_2024_a6_generatingFunction 0 := by
  have h := Filter.EventuallyEq.iteratedDeriv_eq (k + 2)
    putnam_2024_a6_generatingFunction_quadratic
  rw [h]
  have hId : ContDiffAt ℝ (k + 2 : ℕ) (fun x : ℝ => x) 0 := by
    fun_prop
  have h3x : ContDiffAt ℝ (k + 2 : ℕ) (fun x : ℝ => 3 * x) 0 := by
    fun_prop
  have hF : ContDiffAt ℝ (k + 2 : ℕ) putnam_2024_a6_generatingFunction 0 :=
    putnam_2024_a6_generatingFunction_analytic.contDiffAt
  have hFF : ContDiffAt ℝ (k + 2 : ℕ)
      (fun x : ℝ =>
        putnam_2024_a6_generatingFunction x * putnam_2024_a6_generatingFunction x) 0 :=
    hF.mul hF
  have h3xF : ContDiffAt ℝ (k + 2 : ℕ)
      (fun x : ℝ => (3 * x) * putnam_2024_a6_generatingFunction x) 0 :=
    h3x.mul hF
  have h2 : ContDiffAt ℝ (k + 2 : ℕ) (fun _ : ℝ => (2 : ℝ)) 0 := contDiffAt_const
  have h2FF : ContDiffAt ℝ (k + 2 : ℕ)
      (fun x : ℝ =>
        (2 : ℝ) * (putnam_2024_a6_generatingFunction x *
          putnam_2024_a6_generatingFunction x)) 0 :=
    h2.mul hFF
  rw [iteratedDeriv_fun_add hId (h3xF.add h2FF)]
  rw [iteratedDeriv_fun_add h3xF h2FF]
  rw [iteratedDeriv_fun_mul h3x hF]
  rw [iteratedDeriv_const_mul 2 hFF]
  rw [iteratedDeriv_fun_mul hF hF]
  have hsum3 :
      (∑ i ∈ Finset.range (k + 3),
          ((k + 2).choose i : ℝ) *
            iteratedDeriv i (fun x : ℝ => 3 * x) 0 *
            iteratedDeriv (k + 2 - i) putnam_2024_a6_generatingFunction 0) =
        3 * ((k + 2 : ℕ) : ℝ) *
          iteratedDeriv (k + 1) putnam_2024_a6_generatingFunction 0 := by
    simp_rw [putnam_2024_a6_iteratedDeriv_three_mul_id]
    rw [Finset.sum_eq_single 1]
    · have hsub : k + 2 - 1 = k + 1 := by omega
      simp [Nat.choose_one_right, hsub, show k + 1 = 1 + k by omega]
      left
      ring
    · intro b hb hne
      simp [hne]
    · intro hnot
      exact False.elim (hnot (by simp))
  rw [hsum3]
  have hidzero : iteratedDeriv (k + 2) (fun x : ℝ => x) 0 = 0 := by
    simp [iteratedDeriv_fun_id_zero]
  rw [hidzero]
  ring

private theorem putnam_2024_a6_linear_normalization (D : ℕ → ℝ) (k : ℕ) :
    (3 * ((k + 2 : ℕ) : ℝ) * D (k + 1)) / (k + 2).factorial =
      3 * (D (k + 1) / (k + 1).factorial) := by
  have hfac1 : ((k + 1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (k + 1)
  have hfact_nat : (k + 2).factorial = (k + 2) * (k + 1).factorial := by
    rw [show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ]
  have hfact : ((k + 2).factorial : ℝ) =
      ((k + 2 : ℕ) : ℝ) * (k + 1).factorial := by
    exact_mod_cast hfact_nat
  rw [hfact]
  field_simp [hfac1]

private theorem putnam_2024_a6_convolution_term_normalization
    (D : ℕ → ℝ) {k j : ℕ} (hj : j < k + 1) :
    (((k + 2).choose (j + 1) : ℝ) * D (j + 1) * D (k + 1 - j)) /
        (k + 2).factorial =
      (D (j + 1) / (j + 1).factorial) *
        (D (k + 1 - j) / (k + 1 - j).factorial) := by
  have hle : j + 1 ≤ k + 2 := by omega
  have hsub : k + 2 - (j + 1) = k + 1 - j := by omega
  have hfact_nat := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at hfact_nat
  have hfact : (((k + 2).choose (j + 1) : ℕ) : ℝ) *
      (j + 1).factorial * (k + 1 - j).factorial =
      ((k + 2).factorial : ℝ) := by
    exact_mod_cast hfact_nat
  have hfac1 : ((j + 1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (j + 1)
  have hfac2 : ((k + 1 - j).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (k + 1 - j)
  have hfacr : ((k + 2).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (k + 2)
  field_simp [hfac1, hfac2, hfacr]
  rw [← hfact]
  ring

private theorem putnam_2024_a6_convolution_normalization
    (D : ℕ → ℝ) (k : ℕ) (hD0 : D 0 = 0) :
    (∑ i ∈ Finset.range (k + 3),
        ((k + 2).choose i : ℝ) * D i * D (k + 2 - i)) / (k + 2).factorial =
      ∑ j ∈ Finset.range (k + 1),
        (D (j + 1) / (j + 1).factorial) *
          (D (k + 1 - j) / (k + 1 - j).factorial) := by
  rw [Finset.sum_range_succ]
  simp [hD0]
  rw [Finset.sum_range_succ']
  simp [hD0]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  exact putnam_2024_a6_convolution_term_normalization D (by simpa using hj)

private theorem putnam_2024_a6_moment_zero :
    putnam_2024_a6_moment 0 = 1 := by
  simp [putnam_2024_a6_moment, putnam_2024_a6_generatingFunction_deriv_one]

private theorem putnam_2024_a6_moment_succ (k : ℕ) :
    putnam_2024_a6_moment (k + 1) =
      3 * putnam_2024_a6_moment k +
        2 * ∑ j ∈ Finset.range (k + 1),
          putnam_2024_a6_moment j * putnam_2024_a6_moment (k - j) := by
  let D : ℕ → ℝ := fun r => iteratedDeriv r putnam_2024_a6_generatingFunction 0
  have hD0 : D 0 = 0 := by
    simp [D, putnam_2024_a6_generatingFunction_zero]
  have hrec := putnam_2024_a6_generatingFunction_deriv_recurrence k
  change D (k + 2) / (k + 2).factorial =
      3 * (D (k + 1) / (k + 1).factorial) +
        2 * ∑ j ∈ Finset.range (k + 1),
          (D (j + 1) / (j + 1).factorial) *
            (D (k - j + 1) / (k - j + 1).factorial)
  rw [show D (k + 2) =
      3 * ((k + 2 : ℕ) : ℝ) * D (k + 1) +
        2 * ∑ i ∈ Finset.range (k + 3),
          ((k + 2).choose i : ℝ) * D i * D (k + 2 - i) by simpa [D] using hrec]
  rw [add_div, mul_div]
  rw [putnam_2024_a6_linear_normalization D k]
  rw [show (2 * ∑ i ∈ Finset.range (k + 3),
        ((k + 2).choose i : ℝ) * D i * D (k + 2 - i)) / (k + 2).factorial =
        2 * ((∑ i ∈ Finset.range (k + 3),
          ((k + 2).choose i : ℝ) * D i * D (k + 2 - i)) / (k + 2).factorial) by
      ring]
  rw [putnam_2024_a6_convolution_normalization D k hD0]
  have hsum :
      (∑ j ∈ Finset.range (k + 1),
        (D (j + 1) / (j + 1).factorial) *
          (D (k + 1 - j) / (k + 1 - j).factorial)) =
      ∑ j ∈ Finset.range (k + 1),
        (D (j + 1) / (j + 1).factorial) *
          (D (k - j + 1) / (k - j + 1).factorial) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < k + 1 := by simpa using hj
    have hsub : k - j + 1 = k + 1 - j := by omega
    rw [hsub]
  rw [hsum]
  ring

private theorem putnam_2024_a6_momentSeries_sq_coeff (k : ℕ) :
    PowerSeries.coeff k (putnam_2024_a6_momentSeries ^ 2) =
      ∑ j ∈ Finset.range (k + 1), putnam_2024_a6_moment j *
        putnam_2024_a6_moment (k - j) := by
  rw [pow_two, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y => PowerSeries.coeff x putnam_2024_a6_momentSeries *
      PowerSeries.coeff y putnam_2024_a6_momentSeries) k]
  simp [putnam_2024_a6_momentSeries]

private theorem putnam_2024_a6_powerSeries_coeff_natCast (m n : ℕ) :
    PowerSeries.coeff n (m : PowerSeries ℝ) = if n = 0 then (m : ℝ) else 0 := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [Nat.cast_succ, map_add]
      by_cases hn : n = 0 <;> simp [ih, PowerSeries.coeff_one, hn]

private theorem putnam_2024_a6_powerSeries_C_natCast (m : ℕ) :
    (PowerSeries.C (m : ℝ) : PowerSeries ℝ) = m := by
  ext n
  rw [PowerSeries.coeff_C, putnam_2024_a6_powerSeries_coeff_natCast]

private theorem putnam_2024_a6_momentSeries_eq :
    putnam_2024_a6_momentSeries =
      1 + 3 • (PowerSeries.X * putnam_2024_a6_momentSeries) +
        2 • (PowerSeries.X * putnam_2024_a6_momentSeries ^ 2) := by
  ext n
  cases n with
  | zero =>
      simp [putnam_2024_a6_momentSeries, putnam_2024_a6_moment_zero]
  | succ k =>
      simp only [putnam_2024_a6_momentSeries, PowerSeries.coeff_mk, map_add,
        PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add,
        PowerSeries.coeff_smul, map_nsmul]
      rw [putnam_2024_a6_moment_succ k]
      rw [PowerSeries.coeff_succ_X_mul]
      rw [PowerSeries.coeff_succ_X_mul]
      rw [show PowerSeries.coeff k ((PowerSeries.mk putnam_2024_a6_moment) ^ 2) =
          ∑ j ∈ Finset.range (k + 1), putnam_2024_a6_moment j *
            putnam_2024_a6_moment (k - j) by
        simpa [putnam_2024_a6_momentSeries] using
          putnam_2024_a6_momentSeries_sq_coeff k]
      simp only [PowerSeries.coeff_mk, nsmul_eq_mul, Nat.cast_ofNat]

private theorem putnam_2024_a6_momentSeries_shift :
    putnam_2024_a6_seriesShift putnam_2024_a6_momentSeries =
      3 • putnam_2024_a6_momentSeries + 2 • putnam_2024_a6_momentSeries ^ 2 := by
  ext k
  simp only [putnam_2024_a6_seriesShift, putnam_2024_a6_momentSeries,
    PowerSeries.coeff_mk, map_add, PowerSeries.coeff_smul, map_nsmul]
  rw [putnam_2024_a6_moment_succ k]
  rw [show PowerSeries.coeff k ((PowerSeries.mk putnam_2024_a6_moment) ^ 2) =
      ∑ j ∈ Finset.range (k + 1), putnam_2024_a6_moment j *
        putnam_2024_a6_moment (k - j) by
    simpa [putnam_2024_a6_momentSeries] using
      putnam_2024_a6_momentSeries_sq_coeff k]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]

private theorem putnam_2024_a6_momentSeries_sub_one :
    putnam_2024_a6_momentSeries - 1 =
      PowerSeries.X *
        (3 * putnam_2024_a6_momentSeries + 2 * putnam_2024_a6_momentSeries ^ 2) := by
  conv_lhs =>
    rw [putnam_2024_a6_momentSeries_eq]
  simp
  ring

private theorem putnam_2024_a6_pairSeries_one :
    putnam_2024_a6_pairSeries putnam_2024_a6_moment 1 =
      putnam_2024_a6_momentSeries := by
  rw [← Polynomial.monomial_zero_one]
  rw [putnam_2024_a6_pairSeries_monomial]
  ext k
  simp [putnam_2024_a6_shiftSeries, putnam_2024_a6_momentSeries]

private theorem putnam_2024_a6_pairSeries_C (a : ℝ) :
    putnam_2024_a6_pairSeries putnam_2024_a6_moment (Polynomial.C a) =
      a • putnam_2024_a6_momentSeries := by
  rw [← Polynomial.monomial_zero_left (a := a)]
  rw [putnam_2024_a6_pairSeries_monomial]
  ext k
  simp [putnam_2024_a6_shiftSeries, putnam_2024_a6_momentSeries]

private theorem putnam_2024_a6_pairSeries_C_mul (a : ℝ) (p : Polynomial ℝ) :
    putnam_2024_a6_pairSeries putnam_2024_a6_moment (Polynomial.C a * p) =
      a • putnam_2024_a6_pairSeries putnam_2024_a6_moment p := by
  rw [Polynomial.C_mul']
  exact map_smul (putnam_2024_a6_pairSeries putnam_2024_a6_moment) a p

private theorem putnam_2024_a6_pairSeries_X :
    putnam_2024_a6_pairSeries putnam_2024_a6_moment Polynomial.X =
      putnam_2024_a6_seriesShift putnam_2024_a6_momentSeries := by
  simpa [putnam_2024_a6_pairSeries_one] using
    putnam_2024_a6_pairSeries_X_mul putnam_2024_a6_moment (1 : Polynomial ℝ)

private theorem putnam_2024_a6_pairSeries_orthPoly_zero :
    putnam_2024_a6_pairSeries putnam_2024_a6_moment (putnam_2024_a6_orthPoly 0) =
      putnam_2024_a6_momentSeries := by
  simpa [putnam_2024_a6_orthPoly] using putnam_2024_a6_pairSeries_one

private theorem putnam_2024_a6_pairSeries_orthPoly_one :
    putnam_2024_a6_pairSeries putnam_2024_a6_moment (putnam_2024_a6_orthPoly 1) =
      2 • (putnam_2024_a6_momentSeries * (putnam_2024_a6_momentSeries - 1)) := by
  simp only [putnam_2024_a6_orthPoly]
  rw [map_sub, putnam_2024_a6_pairSeries_X,
    putnam_2024_a6_pairSeries_C,
    putnam_2024_a6_momentSeries_shift]
  simp [nsmul_eq_mul, PowerSeries.smul_eq_C_mul, PowerSeries.C_eq_algebraMap]
  have hmap5 : (algebraMap ℝ (PowerSeries ℝ)) (5 : ℝ) = (5 : PowerSeries ℝ) := by
    rw [PowerSeries.algebraMap_eq]
    exact putnam_2024_a6_powerSeries_C_natCast 5
  rw [hmap5]
  ring

private theorem putnam_2024_a6_seriesShift_X_pow_succ_mul (n : ℕ) (φ : PowerSeries ℝ) :
    putnam_2024_a6_seriesShift (PowerSeries.X ^ (n + 1) * φ) =
      PowerSeries.X ^ n * φ := by
  ext k
  simp [putnam_2024_a6_seriesShift]
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  by_cases hk : n ≤ k
  · have hk' : n + 1 ≤ k + 1 := by omega
    have hsub : k + 1 - (n + 1) = k - n := by omega
    simp [hk, hk', hsub]
  · have hk' : ¬n + 1 ≤ k + 1 := by omega
    simp [hk, hk']

private noncomputable def putnam_2024_a6_qSeries (n : ℕ) : PowerSeries ℝ :=
  putnam_2024_a6_momentSeries * (putnam_2024_a6_momentSeries - 1) ^ n

private noncomputable def putnam_2024_a6_uSeries : PowerSeries ℝ :=
  3 * putnam_2024_a6_momentSeries + 2 * putnam_2024_a6_momentSeries ^ 2

private theorem putnam_2024_a6_X_mul_uSeries :
    PowerSeries.X * putnam_2024_a6_uSeries =
      putnam_2024_a6_momentSeries - 1 := by
  rw [putnam_2024_a6_momentSeries_sub_one]
  simp [putnam_2024_a6_uSeries]

private theorem putnam_2024_a6_qSeries_as_X_pow (n : ℕ) :
    putnam_2024_a6_qSeries n =
      PowerSeries.X ^ n *
        (putnam_2024_a6_momentSeries * putnam_2024_a6_uSeries ^ n) := by
  unfold putnam_2024_a6_qSeries
  rw [← putnam_2024_a6_X_mul_uSeries]
  ring

private theorem putnam_2024_a6_uSeries_quadratic :
    putnam_2024_a6_uSeries =
      5 + 7 * (PowerSeries.X * putnam_2024_a6_uSeries) +
        2 * (PowerSeries.X * putnam_2024_a6_uSeries) ^ 2 := by
  rw [putnam_2024_a6_X_mul_uSeries]
  unfold putnam_2024_a6_uSeries
  ring

private theorem putnam_2024_a6_qSeries_shift (n : ℕ) :
    putnam_2024_a6_seriesShift (putnam_2024_a6_qSeries (n + 1)) =
      5 * putnam_2024_a6_qSeries n +
        7 * putnam_2024_a6_qSeries (n + 1) +
          2 * putnam_2024_a6_qSeries (n + 2) := by
  rw [putnam_2024_a6_qSeries_as_X_pow (n + 1),
    putnam_2024_a6_seriesShift_X_pow_succ_mul]
  nth_rewrite 1 [putnam_2024_a6_qSeries_as_X_pow n]
  nth_rewrite 1 [putnam_2024_a6_qSeries_as_X_pow (n + 2)]
  have hpow : putnam_2024_a6_uSeries ^ (n + 1) =
      putnam_2024_a6_uSeries ^ n *
        (5 + 7 * (PowerSeries.X * putnam_2024_a6_uSeries) +
          2 * (PowerSeries.X * putnam_2024_a6_uSeries) ^ 2) := by
    rw [pow_succ]
    conv_lhs =>
      arg 2
      rw [putnam_2024_a6_uSeries_quadratic]
  conv_lhs =>
    rw [hpow]
  ring

private theorem putnam_2024_a6_pairSeries_orthPoly (n : ℕ) :
    putnam_2024_a6_pairSeries putnam_2024_a6_moment (putnam_2024_a6_orthPoly n) =
      ((2 : ℝ) ^ n) • putnam_2024_a6_qSeries n := by
  refine Nat.twoStepInduction
    (motive := fun n => putnam_2024_a6_pairSeries putnam_2024_a6_moment
      (putnam_2024_a6_orthPoly n) = ((2 : ℝ) ^ n) • putnam_2024_a6_qSeries n)
    ?h0 ?h1 ?hstep n
  · simpa [putnam_2024_a6_qSeries] using putnam_2024_a6_pairSeries_orthPoly_zero
  · change putnam_2024_a6_pairSeries putnam_2024_a6_moment (putnam_2024_a6_orthPoly 1) =
      ((2 : ℝ) ^ 1) • putnam_2024_a6_qSeries 1
    rw [putnam_2024_a6_pairSeries_orthPoly_one]
    simp [putnam_2024_a6_qSeries, PowerSeries.smul_eq_C_mul]
    left
    exact (putnam_2024_a6_powerSeries_C_natCast 2).symm
  · intro n hn hn1
    simp only [putnam_2024_a6_orthPoly]
    rw [sub_mul, map_sub, map_sub]
    rw [putnam_2024_a6_pairSeries_X_mul,
      putnam_2024_a6_pairSeries_C_mul, putnam_2024_a6_pairSeries_C_mul]
    rw [hn1, hn]
    rw [putnam_2024_a6_seriesShift_smul, putnam_2024_a6_qSeries_shift]
    simp [smul_add, PowerSeries.smul_eq_C_mul]
    have hC2 : (PowerSeries.C (2 : ℝ) : PowerSeries ℝ) = 2 :=
      putnam_2024_a6_powerSeries_C_natCast 2
    have hC7 : (PowerSeries.C (7 : ℝ) : PowerSeries ℝ) = 7 :=
      putnam_2024_a6_powerSeries_C_natCast 7
    have hC10 : (PowerSeries.C (10 : ℝ) : PowerSeries ℝ) = 10 :=
      putnam_2024_a6_powerSeries_C_natCast 10
    rw [hC2, hC7, hC10]
    ring_nf

private theorem putnam_2024_a6_orthPoly_isMonicOfDegree (n : ℕ) :
    Polynomial.IsMonicOfDegree (putnam_2024_a6_orthPoly n) n := by
  refine Nat.twoStepInduction
    (motive := fun n => Polynomial.IsMonicOfDegree (putnam_2024_a6_orthPoly n) n)
    ?h0 ?h1 ?hstep n
  · simp [putnam_2024_a6_orthPoly]
  · simpa [putnam_2024_a6_orthPoly] using
      (Polynomial.isMonicOfDegree_X_sub_one (R := ℝ) (5 : ℝ))
  · intro n hn hn1
    simp only [putnam_2024_a6_orthPoly]
    have hlin : Polynomial.IsMonicOfDegree
        (Polynomial.X - Polynomial.C (7 : ℝ)) 1 :=
      Polynomial.isMonicOfDegree_X_sub_one (R := ℝ) (7 : ℝ)
    have hmain : Polynomial.IsMonicOfDegree
        ((Polynomial.X - Polynomial.C (7 : ℝ)) *
          putnam_2024_a6_orthPoly (n + 1)) (n + 2) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlin.mul hn1
    have hlow : (Polynomial.C (10 : ℝ) * putnam_2024_a6_orthPoly n).natDegree < n + 2 := by
      calc
        (Polynomial.C (10 : ℝ) * putnam_2024_a6_orthPoly n).natDegree
            ≤ (putnam_2024_a6_orthPoly n).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ = n := hn.natDegree_eq
        _ < n + 2 := by omega
    exact hmain.sub hlow

private theorem putnam_2024_a6_orthPoly_natDegree (n : ℕ) :
    (putnam_2024_a6_orthPoly n).natDegree = n :=
  (putnam_2024_a6_orthPoly_isMonicOfDegree n).natDegree_eq

private theorem putnam_2024_a6_orthPoly_monic (n : ℕ) :
    (putnam_2024_a6_orthPoly n).Monic :=
  (putnam_2024_a6_orthPoly_isMonicOfDegree n).monic

private theorem putnam_2024_a6_momentSeries_coeff_zero :
    PowerSeries.coeff 0 putnam_2024_a6_momentSeries = 1 := by
  simp [putnam_2024_a6_momentSeries, putnam_2024_a6_moment_zero]

private theorem putnam_2024_a6_powerSeries_constantCoeff_natCast (m : ℕ) :
    PowerSeries.constantCoeff (m : PowerSeries ℝ) = (m : ℝ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [putnam_2024_a6_powerSeries_coeff_natCast]

private theorem putnam_2024_a6_uSeries_coeff_zero :
    PowerSeries.coeff 0 putnam_2024_a6_uSeries = 5 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [putnam_2024_a6_uSeries,
    putnam_2024_a6_momentSeries, putnam_2024_a6_moment_zero]
  have h3 : PowerSeries.constantCoeff (3 : PowerSeries ℝ) = (3 : ℝ) :=
    putnam_2024_a6_powerSeries_constantCoeff_natCast 3
  have h2 : PowerSeries.constantCoeff (2 : PowerSeries ℝ) = (2 : ℝ) :=
    putnam_2024_a6_powerSeries_constantCoeff_natCast 2
  rw [h3, h2]
  norm_num

private theorem putnam_2024_a6_qSeries_coeff_lt {n k : ℕ} (hk : k < n) :
    PowerSeries.coeff k (putnam_2024_a6_qSeries n) = 0 := by
  rw [putnam_2024_a6_qSeries_as_X_pow, PowerSeries.coeff_X_pow_mul']
  simp [not_le_of_gt hk]

private theorem putnam_2024_a6_qSeries_coeff_self (n : ℕ) :
    PowerSeries.coeff n (putnam_2024_a6_qSeries n) = 5 ^ n := by
  rw [putnam_2024_a6_qSeries_as_X_pow, PowerSeries.coeff_X_pow_mul']
  simp only [le_rfl, ↓reduceIte, tsub_self]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply putnam_2024_a6_momentSeries,
    putnam_2024_a6_momentSeries_coeff_zero,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply putnam_2024_a6_uSeries,
    putnam_2024_a6_uSeries_coeff_zero]
  simp

private theorem putnam_2024_a6_pairSeries_orthPoly_coeff_lt {n k : ℕ} (hk : k < n) :
    PowerSeries.coeff k
        (putnam_2024_a6_pairSeries putnam_2024_a6_moment
          (putnam_2024_a6_orthPoly n)) = 0 := by
  rw [putnam_2024_a6_pairSeries_orthPoly n]
  simp [putnam_2024_a6_qSeries_coeff_lt hk]

private theorem putnam_2024_a6_pairSeries_orthPoly_coeff_self (n : ℕ) :
    PowerSeries.coeff n
        (putnam_2024_a6_pairSeries putnam_2024_a6_moment
          (putnam_2024_a6_orthPoly n)) = 10 ^ n := by
  rw [putnam_2024_a6_pairSeries_orthPoly n]
  rw [PowerSeries.coeff_smul, putnam_2024_a6_qSeries_coeff_self]
  change (2 : ℝ) ^ n * 5 ^ n = 10 ^ n
  rw [← mul_pow]
  norm_num

private theorem putnam_2024_a6_pairSeries_coeff_eq_fin_sum
    (m : ℕ → ℝ) {n : ℕ} (p : Polynomial ℝ) (hp : p.natDegree < n) (r : ℕ) :
    PowerSeries.coeff r (putnam_2024_a6_pairSeries m p) =
      ∑ k : Fin n, p.coeff k * m (k + r) := by
  conv_lhs =>
    rw [p.as_sum_range' n hp]
  rw [map_sum]
  rw [map_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  rw [putnam_2024_a6_pairSeries_monomial]
  simp [putnam_2024_a6_shiftSeries, smul_eq_mul]

private noncomputable def putnam_2024_a6_momentMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => putnam_2024_a6_moment (i + j)

private noncomputable def putnam_2024_a6_coeffMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (putnam_2024_a6_orthPoly j).coeff i

private theorem putnam_2024_a6_moment_mul_coeffMatrix_apply
    (n : ℕ) (i j : Fin n) :
    (putnam_2024_a6_momentMatrix n * putnam_2024_a6_coeffMatrix n) i j =
      PowerSeries.coeff i
        (putnam_2024_a6_pairSeries putnam_2024_a6_moment
          (putnam_2024_a6_orthPoly j)) := by
  rw [Matrix.mul_apply]
  rw [putnam_2024_a6_pairSeries_coeff_eq_fin_sum putnam_2024_a6_moment
    (putnam_2024_a6_orthPoly j) (by
      rw [putnam_2024_a6_orthPoly_natDegree]
      exact j.2) i]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [putnam_2024_a6_momentMatrix, putnam_2024_a6_coeffMatrix, Matrix.of_apply]
  rw [Nat.add_comm (i : ℕ) (k : ℕ)]
  ring

private theorem putnam_2024_a6_moment_mul_coeffMatrix_blockTriangular (n : ℕ) :
    Matrix.BlockTriangular
      (putnam_2024_a6_momentMatrix n * putnam_2024_a6_coeffMatrix n) OrderDual.toDual := by
  intro i j hij
  rw [putnam_2024_a6_moment_mul_coeffMatrix_apply]
  exact putnam_2024_a6_pairSeries_orthPoly_coeff_lt (by simpa using hij)

private theorem putnam_2024_a6_moment_mul_coeffMatrix_diag (n : ℕ) (i : Fin n) :
    (putnam_2024_a6_momentMatrix n * putnam_2024_a6_coeffMatrix n) i i =
      10 ^ (i : ℕ) := by
  rw [putnam_2024_a6_moment_mul_coeffMatrix_apply]
  exact putnam_2024_a6_pairSeries_orthPoly_coeff_self i

private theorem putnam_2024_a6_coeffMatrix_det (n : ℕ) :
    (putnam_2024_a6_coeffMatrix n).det = 1 := by
  simpa [putnam_2024_a6_coeffMatrix] using
    Matrix.det_matrixOfPolynomials
      (fun i : Fin n => putnam_2024_a6_orthPoly i)
      (fun i => putnam_2024_a6_orthPoly_natDegree i)
      (fun i => putnam_2024_a6_orthPoly_monic i)

private theorem putnam_2024_a6_fin_prod_pow (n : ℕ) :
    (∏ i : Fin n, (10 : ℝ) ^ (i : ℕ)) =
      10 ^ (n * (n - 1) / 2 : ℕ) := by
  calc
    (∏ i : Fin n, (10 : ℝ) ^ (i : ℕ))
        = 10 ^ (∑ i : Fin n, (i : ℕ)) := by
          simpa using (Finset.prod_pow_eq_pow_sum
            (Finset.univ : Finset (Fin n)) (fun i : Fin n => (i : ℕ)) (10 : ℝ))
    _ = 10 ^ (n * (n - 1) / 2 : ℕ) := by
          congr 1
          calc
            (∑ i : Fin n, (i : ℕ)) = ∑ i ∈ Finset.range n, i := by
              simpa using (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n)
            _ = n * (n - 1) / 2 := Finset.sum_range_id n

private theorem putnam_2024_a6_moment_det (n : ℕ) :
    (putnam_2024_a6_momentMatrix n).det =
      10 ^ (n * (n - 1) / 2 : ℕ) := by
  have htri :
      (putnam_2024_a6_momentMatrix n * putnam_2024_a6_coeffMatrix n).det =
        ∏ i : Fin n, (10 : ℝ) ^ (i : ℕ) := by
    rw [Matrix.det_of_lowerTriangular
      (putnam_2024_a6_momentMatrix n * putnam_2024_a6_coeffMatrix n)
      (putnam_2024_a6_moment_mul_coeffMatrix_blockTriangular n)]
    apply Finset.prod_congr rfl
    intro i hi
    exact putnam_2024_a6_moment_mul_coeffMatrix_diag n i
  rw [Matrix.det_mul, putnam_2024_a6_coeffMatrix_det, mul_one] at htri
  rw [htri, putnam_2024_a6_fin_prod_pow]

private theorem putnam_2024_a6_coeff_eq
    (c : ℕ → ℝ)
    (h₀ : ∀ᶠ x in 𝓝 0,
      HasSum (fun k => c k * x ^ k) ((1 - 3 * x - √(1 - 14 * x + 9 * x ^ 2)) / 4))
    (k : ℕ) :
    c k = iteratedDeriv k putnam_2024_a6_generatingFunction 0 / k.factorial := by
  have hseries : HasFPowerSeriesAt putnam_2024_a6_generatingFunction
      (FormalMultilinearSeries.ofScalars ℝ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [h₀] with x hx
    simpa [putnam_2024_a6_generatingFunction, mul_comm] using hx
  have htaylor := putnam_2024_a6_generatingFunction_analytic.hasFPowerSeriesAt
  have heq := hseries.eq_formalMultilinearSeries htaylor
  have hcoeff := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p.coeff k) heq
  simpa using hcoeff

/--
Let $c_0, c_1, c_2, ...$ be a sequence defined so that
$$\frac{1 - 3x - \sqrt{1 - 14x + 9x^2}}{4} = \sum_{k=0}^\infty c_k x^k$$
for sufficiently small $x$.
For a positive integer $n$, let $A$ be the $n$-by-$n$ matrix whose
$(i, j)$-entry is $c_{i+j-1}$ for $i$ and $j$ in $\{1, 2, ..., n\}$.
Find the determinant of $A$.
-/
theorem putnam_2024_a6
    (c : ℕ → ℝ)
    (n : ℕ)
    (h₀ : ∀ᶠ x in 𝓝 0,
      HasSum (fun k => c k * x ^ k) ((1 - 3 * x - √(1 - 14 * x + 9 * x ^ 2)) / 4))
    (h₁ : 0 < n) :
    (Matrix.of fun (i j : Fin n) => c (i + j + 1)).det = putnam_2024_a6_solution n :=
  by
  have _ := h₁
  have hcoeff := putnam_2024_a6_coeff_eq c h₀
  have hmatrix :
      (Matrix.of fun (i j : Fin n) => c (i + j + 1)) =
        putnam_2024_a6_momentMatrix n := by
    ext i j
    simpa [putnam_2024_a6_moment, putnam_2024_a6_momentMatrix] using
      hcoeff (i + j + 1)
  rw [hmatrix, putnam_2024_a6_moment_det]
