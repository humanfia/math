import Submission.ChudnovskyEvaluation
import Mathlib.RingTheory.PowerSeries.Derivative

namespace Submission.Helpers

open Nat PowerSeries

noncomputable def chudnovskyEulerDeriv (f : ℝ⟦X⟧) : ℝ⟦X⟧ :=
  PowerSeries.X * PowerSeries.derivative ℝ f

lemma coeff_chudnovskyEulerDeriv (f : ℝ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (chudnovskyEulerDeriv f) =
      (n : ℝ) * PowerSeries.coeff n f := by
  cases n with
  | zero => simp [chudnovskyEulerDeriv, PowerSeries.coeff_zero_X_mul]
  | succ n =>
      rw [chudnovskyEulerDeriv, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative]
      push_cast
      ring

lemma chudnovskyEulerDeriv_add (f g : ℝ⟦X⟧) :
    chudnovskyEulerDeriv (f + g) = chudnovskyEulerDeriv f + chudnovskyEulerDeriv g := by
  simp [chudnovskyEulerDeriv, mul_add]

lemma chudnovskyEulerDeriv_sub (f g : ℝ⟦X⟧) :
    chudnovskyEulerDeriv (f - g) = chudnovskyEulerDeriv f - chudnovskyEulerDeriv g := by
  simp [chudnovskyEulerDeriv, mul_sub]

lemma chudnovskyEulerDeriv_mul (f g : ℝ⟦X⟧) :
    chudnovskyEulerDeriv (f * g) =
      chudnovskyEulerDeriv f * g + f * chudnovskyEulerDeriv g := by
  simp only [chudnovskyEulerDeriv, Derivation.leibniz, smul_eq_mul]
  ring

lemma chudnovskyEulerDeriv_X :
    chudnovskyEulerDeriv (PowerSeries.X : ℝ⟦X⟧) = PowerSeries.X := by
  simp [chudnovskyEulerDeriv]

@[simp] lemma chudnovskyEulerDeriv_C (r : ℝ) :
    chudnovskyEulerDeriv (PowerSeries.C r) = 0 := by
  simp [chudnovskyEulerDeriv]

noncomputable def chudnovskyGaussCoeff (n : ℕ) : ℝ :=
  1728 ^ n * (ascPochhammer ℝ n).eval (1 / 12 : ℝ) *
    (ascPochhammer ℝ n).eval (5 / 12 : ℝ) / ((Nat.factorial n : ℝ) ^ 2)

lemma chudnovskyGaussCoeff_succ (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ 2 * chudnovskyGaussCoeff (n + 1) =
      12 * (12 * (n : ℝ) + 1) * (12 * (n : ℝ) + 5) * chudnovskyGaussCoeff n := by
  simp only [chudnovskyGaussCoeff, pow_succ, ascPochhammer_succ_eval,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : ((Nat.factorial n : ℝ) ^ 2) ≠ 0 := by positivity
  have hns : ((((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ)) ^ 2) ≠ 0 := by positivity
  field_simp [hn, hns]
  ring

noncomputable def chudnovskyGaussSeries : ℝ⟦X⟧ :=
  PowerSeries.mk chudnovskyGaussCoeff

@[simp] lemma coeff_chudnovskyGaussSeries (n : ℕ) :
    PowerSeries.coeff n chudnovskyGaussSeries = chudnovskyGaussCoeff n := by
  simp [chudnovskyGaussSeries]

lemma chudnovskyGaussSeries_ode :
    chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSeries) =
      PowerSeries.X *
        (PowerSeries.C 1728 *
            chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSeries) +
          PowerSeries.C 864 * chudnovskyEulerDeriv chudnovskyGaussSeries +
          PowerSeries.C 60 * chudnovskyGaussSeries) := by
  ext (_ | n)
  · simp [coeff_chudnovskyEulerDeriv]
  · simp only [coeff_chudnovskyEulerDeriv, PowerSeries.coeff_succ_X_mul,
      map_add, coeff_chudnovskyGaussSeries]
    simp only [PowerSeries.coeff_C_mul]
    simp only [coeff_chudnovskyEulerDeriv, coeff_chudnovskyGaussSeries]
    push_cast
    convert chudnovskyGaussCoeff_succ n using 1 <;> push_cast <;> ring

lemma chudnovskyGaussSeries_ode_deriv :
    chudnovskyEulerDeriv
        (chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSeries)) =
      PowerSeries.X *
        (PowerSeries.C 1728 *
            chudnovskyEulerDeriv
              (chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSeries)) +
          PowerSeries.C 2592 *
            chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSeries) +
          PowerSeries.C 924 * chudnovskyEulerDeriv chudnovskyGaussSeries +
          PowerSeries.C 60 * chudnovskyGaussSeries) := by
  have h := congrArg chudnovskyEulerDeriv chudnovskyGaussSeries_ode
  simp only [chudnovskyEulerDeriv_mul, chudnovskyEulerDeriv_add,
    chudnovskyEulerDeriv_X, chudnovskyEulerDeriv_C, zero_mul, zero_add] at h
  have h2592 : PowerSeries.C (2592 : ℝ) = PowerSeries.C 1728 + PowerSeries.C 864 := by
    rw [← map_add]
    norm_num
  have h924 : PowerSeries.C (924 : ℝ) = PowerSeries.C 864 + PowerSeries.C 60 := by
    rw [← map_add]
    norm_num
  rw [h2592, h924]
  convert h using 1
  ring

noncomputable def chudnovskyGaussSquareSeries : ℝ⟦X⟧ :=
  chudnovskyGaussSeries * chudnovskyGaussSeries

lemma chudnovskyEulerDeriv_gaussSquare :
    chudnovskyEulerDeriv chudnovskyGaussSquareSeries =
      2 * chudnovskyGaussSeries * chudnovskyEulerDeriv chudnovskyGaussSeries := by
  rw [chudnovskyGaussSquareSeries, chudnovskyEulerDeriv_mul]
  ring

lemma chudnovskyEulerDeriv_two_gaussSquare :
    chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSquareSeries) =
      2 * chudnovskyEulerDeriv chudnovskyGaussSeries ^ 2 +
        2 * chudnovskyGaussSeries *
          chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSeries) := by
  simp only [chudnovskyGaussSquareSeries, chudnovskyEulerDeriv_mul,
    chudnovskyEulerDeriv_add]
  ring

lemma chudnovskyEulerDeriv_three_gaussSquare :
    chudnovskyEulerDeriv
        (chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSquareSeries)) =
      6 * chudnovskyEulerDeriv chudnovskyGaussSeries *
          chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSeries) +
        2 * chudnovskyGaussSeries *
          chudnovskyEulerDeriv
            (chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSeries)) := by
  simp only [chudnovskyGaussSquareSeries, chudnovskyEulerDeriv_mul,
    chudnovskyEulerDeriv_add]
  ring

lemma chudnovskyGaussSquareSeries_ode :
    chudnovskyEulerDeriv
        (chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSquareSeries)) =
      PowerSeries.X *
        (PowerSeries.C 1728 *
            chudnovskyEulerDeriv
              (chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSquareSeries)) +
          PowerSeries.C 2592 *
            chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSquareSeries) +
          PowerSeries.C 1104 * chudnovskyEulerDeriv chudnovskyGaussSquareSeries +
          PowerSeries.C 120 * chudnovskyGaussSquareSeries) := by
  apply sub_eq_zero.mp
  calc
    chudnovskyEulerDeriv
          (chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSquareSeries)) -
        PowerSeries.X *
          (PowerSeries.C 1728 *
              chudnovskyEulerDeriv
                (chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSquareSeries)) +
            PowerSeries.C 2592 *
              chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSquareSeries) +
            PowerSeries.C 1104 * chudnovskyEulerDeriv chudnovskyGaussSquareSeries +
            PowerSeries.C 120 * chudnovskyGaussSquareSeries) =
        6 * chudnovskyEulerDeriv chudnovskyGaussSeries *
            (chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSeries) -
              PowerSeries.X *
                (PowerSeries.C 1728 *
                    chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSeries) +
                  PowerSeries.C 864 * chudnovskyEulerDeriv chudnovskyGaussSeries +
                  PowerSeries.C 60 * chudnovskyGaussSeries)) +
          2 * chudnovskyGaussSeries *
            (chudnovskyEulerDeriv
                (chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSeries)) -
              PowerSeries.X *
                (PowerSeries.C 1728 *
                    chudnovskyEulerDeriv
                      (chudnovskyEulerDeriv
                        (chudnovskyEulerDeriv chudnovskyGaussSeries)) +
                  PowerSeries.C 2592 *
                    chudnovskyEulerDeriv (chudnovskyEulerDeriv chudnovskyGaussSeries) +
                  PowerSeries.C 924 * chudnovskyEulerDeriv chudnovskyGaussSeries +
                  PowerSeries.C 60 * chudnovskyGaussSeries)) := by
        rw [chudnovskyEulerDeriv_three_gaussSquare,
          chudnovskyEulerDeriv_two_gaussSquare, chudnovskyEulerDeriv_gaussSquare,
          chudnovskyGaussSquareSeries]
        have h1104 :
            PowerSeries.C (1104 : ℝ) =
              PowerSeries.C 924 + PowerSeries.C 60 + PowerSeries.C 60 + PowerSeries.C 60 := by
          rw [← map_add, ← map_add, ← map_add]
          norm_num
        have h120 :
            PowerSeries.C (120 : ℝ) = PowerSeries.C 60 + PowerSeries.C 60 := by
          rw [← map_add]
          norm_num
        have h2592 :
            PowerSeries.C (2592 : ℝ) =
              PowerSeries.C 864 + PowerSeries.C 864 + PowerSeries.C 864 := by
          rw [← map_add, ← map_add]
          norm_num
        rw [h1104, h120, h2592]
        ring
    _ = 0 := by
      have hzero := sub_eq_zero.mpr chudnovskyGaussSeries_ode
      have hzero' := sub_eq_zero.mpr chudnovskyGaussSeries_ode_deriv
      simp only [hzero, hzero', mul_zero, add_zero]

lemma coeff_chudnovskyGaussSquareSeries_succ (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ 3 *
        PowerSeries.coeff (n + 1) chudnovskyGaussSquareSeries =
      24 * (2 * (n : ℝ) + 1) * (6 * (n : ℝ) + 1) * (6 * (n : ℝ) + 5) *
        PowerSeries.coeff n chudnovskyGaussSquareSeries := by
  have h := congrArg (PowerSeries.coeff (n + 1)) chudnovskyGaussSquareSeries_ode
  simp only [coeff_chudnovskyEulerDeriv, PowerSeries.coeff_succ_X_mul,
    map_add, PowerSeries.coeff_C_mul] at h
  push_cast at h
  convert h using 1
  all_goals push_cast
  all_goals ring

noncomputable def chudnovskyCoreSeries : ℝ⟦X⟧ :=
  PowerSeries.mk chudnovskyCoreCoeff

@[simp] lemma coeff_chudnovskyCoreSeries (n : ℕ) :
    PowerSeries.coeff n chudnovskyCoreSeries = chudnovskyCoreCoeff n := by
  simp [chudnovskyCoreSeries]

theorem chudnovskyGaussSquareSeries_eq_coreSeries :
    chudnovskyGaussSquareSeries = chudnovskyCoreSeries := by
  ext n
  induction n with
  | zero =>
      simp [chudnovskyGaussSquareSeries, chudnovskyGaussSeries,
        chudnovskyGaussCoeff, chudnovskyCoreSeries, chudnovskyCoreCoeff,
        PowerSeries.coeff_mul]
  | succ n ih =>
      have hn : (((n + 1 : ℕ) : ℝ) ^ 3) ≠ 0 := by positivity
      apply mul_left_cancel₀ hn
      rw [coeff_chudnovskyGaussSquareSeries_succ, coeff_chudnovskyCoreSeries,
        chudnovskyCoreCoeff_succ, ih]
      rw [coeff_chudnovskyCoreSeries]

lemma chudnovskyGaussCoeff_nonneg (n : ℕ) : 0 ≤ chudnovskyGaussCoeff n := by
  induction n with
  | zero => norm_num [chudnovskyGaussCoeff, ascPochhammer_zero]
  | succ n ih =>
      have hd : 0 < (((n + 1 : ℕ) : ℝ) ^ 2) := by positivity
      by_contra hn
      have hneg :
          (((n + 1 : ℕ) : ℝ) ^ 2) * chudnovskyGaussCoeff (n + 1) < 0 :=
        mul_neg_of_pos_of_neg hd (lt_of_not_ge hn)
      rw [chudnovskyGaussCoeff_succ] at hneg
      have hnonneg :
          0 ≤ 12 * (12 * (n : ℝ) + 1) * (12 * (n : ℝ) + 5) *
            chudnovskyGaussCoeff n := by positivity
      linarith

lemma chudnovskyGaussCoeff_le_pow (n : ℕ) :
    chudnovskyGaussCoeff n ≤ (1728 : ℝ) ^ n := by
  induction n with
  | zero => norm_num [chudnovskyGaussCoeff, ascPochhammer_zero]
  | succ n ih =>
      have hd : 0 < (((n + 1 : ℕ) : ℝ) ^ 2) := by positivity
      have hfactor :
          12 * (12 * (n : ℝ) + 1) * (12 * (n : ℝ) + 5) ≤
            1728 * (((n + 1 : ℕ) : ℝ) ^ 2) := by
        push_cast
        have hn : 0 ≤ (n : ℝ) := by positivity
        nlinarith
      have hmul :
          12 * (12 * (n : ℝ) + 1) * (12 * (n : ℝ) + 5) *
              chudnovskyGaussCoeff n ≤
            1728 * (((n + 1 : ℕ) : ℝ) ^ 2) * (1728 : ℝ) ^ n := by
        calc
          _ ≤ (1728 * (((n + 1 : ℕ) : ℝ) ^ 2)) * chudnovskyGaussCoeff n := by
            gcongr
            exact chudnovskyGaussCoeff_nonneg n
          _ ≤ 1728 * (((n + 1 : ℕ) : ℝ) ^ 2) * (1728 : ℝ) ^ n := by
            gcongr
      apply le_of_mul_le_mul_left _ hd
      rw [chudnovskyGaussCoeff_succ]
      calc
        _ ≤ 1728 * (((n + 1 : ℕ) : ℝ) ^ 2) * (1728 : ℝ) ^ n := hmul
        _ = (((n + 1 : ℕ) : ℝ) ^ 2) * (1728 : ℝ) ^ (n + 1) := by
          rw [pow_succ]
          ring

noncomputable abbrev chudnovskyGaussRatio : ℝ := 1728 * ‖z0‖

lemma chudnovskyGaussRatio_nonneg : 0 ≤ chudnovskyGaussRatio := by
  unfold chudnovskyGaussRatio
  positivity

lemma chudnovskyGaussRatio_lt_one : chudnovskyGaussRatio < 1 := by
  unfold chudnovskyGaussRatio z0
  norm_num [Real.norm_eq_abs]

lemma summable_norm_chudnovskyGaussTerm :
    Summable fun n : ℕ ↦ ‖chudnovskyGaussCoeff n * z0 ^ n‖ := by
  refine Summable.of_nonneg_of_le
    (f := fun n : ℕ ↦ chudnovskyGaussRatio ^ n)
    (g := fun n : ℕ ↦ ‖chudnovskyGaussCoeff n * z0 ^ n‖)
    (fun n ↦ norm_nonneg _) ?_ ?_
  · intro n
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (chudnovskyGaussCoeff_nonneg n)]
    calc
      chudnovskyGaussCoeff n * ‖z0‖ ^ n ≤ (1728 : ℝ) ^ n * ‖z0‖ ^ n := by
        exact mul_le_mul_of_nonneg_right (chudnovskyGaussCoeff_le_pow n) (by positivity)
      _ = chudnovskyGaussRatio ^ n := by rw [chudnovskyGaussRatio, mul_pow]
  · exact summable_geometric_of_lt_one chudnovskyGaussRatio_nonneg
      chudnovskyGaussRatio_lt_one

lemma summable_chudnovskyGaussTerm :
    Summable fun n : ℕ ↦ chudnovskyGaussCoeff n * z0 ^ n :=
  summable_norm_chudnovskyGaussTerm.of_norm

noncomputable def chudnovskyGaussF (x : ℝ) : ℝ :=
  ∑' n : ℕ, chudnovskyGaussCoeff n * x ^ n

lemma chudnovskyEulerDeriv_gaussSquare_add :
    chudnovskyEulerDeriv chudnovskyGaussSquareSeries =
      chudnovskyGaussSeries * chudnovskyEulerDeriv chudnovskyGaussSeries +
        chudnovskyGaussSeries * chudnovskyEulerDeriv chudnovskyGaussSeries := by
  rw [chudnovskyGaussSquareSeries, chudnovskyEulerDeriv_mul]
  ring

lemma chudnovskyCoreCoeff_weighted_eq_gaussConvolution (n : ℕ) :
    (n : ℝ) * chudnovskyCoreCoeff n =
      (∑ kl ∈ Finset.antidiagonal n,
        chudnovskyGaussCoeff kl.1 * ((kl.2 : ℝ) * chudnovskyGaussCoeff kl.2)) +
      ∑ kl ∈ Finset.antidiagonal n,
        chudnovskyGaussCoeff kl.1 * ((kl.2 : ℝ) * chudnovskyGaussCoeff kl.2) := by
  have hformal :
      chudnovskyEulerDeriv chudnovskyCoreSeries =
        chudnovskyGaussSeries * chudnovskyEulerDeriv chudnovskyGaussSeries +
          chudnovskyGaussSeries * chudnovskyEulerDeriv chudnovskyGaussSeries := by
    rw [← chudnovskyGaussSquareSeries_eq_coreSeries]
    exact chudnovskyEulerDeriv_gaussSquare_add
  have h := congrArg (PowerSeries.coeff n) hformal
  simp only [coeff_chudnovskyEulerDeriv, coeff_chudnovskyCoreSeries, map_add,
    PowerSeries.coeff_mul, coeff_chudnovskyGaussSeries] at h
  exact h

lemma summable_norm_chudnovskyGaussMomentTerm :
    Summable fun n : ℕ ↦ ‖(n : ℝ) * chudnovskyGaussCoeff n * z0 ^ n‖ := by
  have hrnorm : ‖chudnovskyGaussRatio‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg chudnovskyGaussRatio_nonneg]
    exact chudnovskyGaussRatio_lt_one
  have hmajorant : Summable fun n : ℕ ↦ (n : ℝ) * chudnovskyGaussRatio ^ n := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hrnorm)
  refine Summable.of_nonneg_of_le
    (f := fun n : ℕ ↦ (n : ℝ) * chudnovskyGaussRatio ^ n)
    (g := fun n : ℕ ↦ ‖(n : ℝ) * chudnovskyGaussCoeff n * z0 ^ n‖)
    (fun n ↦ norm_nonneg _) ?_ hmajorant
  intro n
  simp only [norm_mul, norm_pow, norm_natCast,
    Real.norm_of_nonneg (chudnovskyGaussCoeff_nonneg n)]
  calc
    (n : ℝ) * chudnovskyGaussCoeff n * ‖z0‖ ^ n ≤
        (n : ℝ) * (1728 : ℝ) ^ n * ‖z0‖ ^ n := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (chudnovskyGaussCoeff_le_pow n) (by positivity))
        (by positivity)
    _ = (n : ℝ) * chudnovskyGaussRatio ^ n := by
      rw [chudnovskyGaussRatio, mul_pow]
      ring

lemma summable_chudnovskyGaussMomentTerm :
    Summable fun n : ℕ ↦ (n : ℝ) * chudnovskyGaussCoeff n * z0 ^ n :=
  summable_norm_chudnovskyGaussMomentTerm.of_norm

noncomputable def chudnovskyGaussMoment : ℝ :=
  ∑' n : ℕ, (n : ℝ) * chudnovskyGaussCoeff n * z0 ^ n

theorem chudnovskyF_z0_eq_gaussF_sq :
    chudnovskyF z0 = chudnovskyGaussF z0 ^ 2 := by
  rw [chudnovskyF_eq_tsum, chudnovskyGaussF, pow_two]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    summable_norm_chudnovskyGaussTerm summable_norm_chudnovskyGaussTerm]
  apply tsum_congr
  intro n
  symm
  calc
    (∑ kl ∈ Finset.antidiagonal n,
        (chudnovskyGaussCoeff kl.1 * z0 ^ kl.1) *
          (chudnovskyGaussCoeff kl.2 * z0 ^ kl.2)) =
        (∑ kl ∈ Finset.antidiagonal n,
          chudnovskyGaussCoeff kl.1 * chudnovskyGaussCoeff kl.2) * z0 ^ n := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro kl hkl
      rw [Finset.mem_antidiagonal] at hkl
      rw [← hkl, pow_add]
      ring
    _ = PowerSeries.coeff n chudnovskyGaussSquareSeries * z0 ^ n := by
      rw [chudnovskyGaussSquareSeries, PowerSeries.coeff_mul]
      simp only [coeff_chudnovskyGaussSeries]
    _ = chudnovskyCoreCoeff n * z0 ^ n := by
      rw [chudnovskyGaussSquareSeries_eq_coreSeries, coeff_chudnovskyCoreSeries]

theorem chudnovskyMoment_one_eq_gauss :
    chudnovskyMoment 1 = 2 * chudnovskyGaussF z0 * chudnovskyGaussMoment := by
  rw [chudnovskyMoment, chudnovskyGaussF, chudnovskyGaussMoment]
  simp only [pow_one]
  rw [mul_assoc]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    summable_norm_chudnovskyGaussTerm summable_norm_chudnovskyGaussMomentTerm]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  calc
    (n : ℝ) * chudnovskyCoreCoeff n * z0 ^ n =
        ((∑ kl ∈ Finset.antidiagonal n,
            chudnovskyGaussCoeff kl.1 * ((kl.2 : ℝ) * chudnovskyGaussCoeff kl.2)) +
          ∑ kl ∈ Finset.antidiagonal n,
            chudnovskyGaussCoeff kl.1 * ((kl.2 : ℝ) * chudnovskyGaussCoeff kl.2)) *
          z0 ^ n := by
      rw [chudnovskyCoreCoeff_weighted_eq_gaussConvolution]
    _ = 2 *
        ∑ kl ∈ Finset.antidiagonal n,
          (chudnovskyGaussCoeff kl.1 * z0 ^ kl.1) *
            ((kl.2 : ℝ) * chudnovskyGaussCoeff kl.2 * z0 ^ kl.2) := by
      have hsum :
          (∑ kl ∈ Finset.antidiagonal n,
            (chudnovskyGaussCoeff kl.1 * z0 ^ kl.1) *
              ((kl.2 : ℝ) * chudnovskyGaussCoeff kl.2 * z0 ^ kl.2)) =
            (∑ kl ∈ Finset.antidiagonal n,
              chudnovskyGaussCoeff kl.1 * ((kl.2 : ℝ) * chudnovskyGaussCoeff kl.2)) *
              z0 ^ n := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro kl hkl
        rw [Finset.mem_antidiagonal] at hkl
        rw [← hkl, pow_add]
        ring
      rw [hsum]
      ring

theorem chudnovskySum_eq_gauss :
    chudnovskySum =
      12 / (640320 : ℝ) ^ (3 / 2 : ℝ) * chudnovskyGaussF z0 *
        (2 * 545140134 * chudnovskyGaussMoment + 13591409 * chudnovskyGaussF z0) := by
  rw [chudnovskySum_eq_value_deriv, ← chudnovskyMoment_one,
    chudnovskyMoment_one_eq_gauss, chudnovskyF_z0_eq_gaussF_sq]
  ring

theorem chudnovskyGaussF_eq_ordinaryHypergeometric (x : ℝ) :
    chudnovskyGaussF x = ₂F₁ (1 / 12 : ℝ) (5 / 12 : ℝ) 1 (1728 * x) := by
  rw [chudnovskyGaussF, ordinaryHypergeometric_eq_tsum]
  apply tsum_congr
  intro n
  simp only [smul_eq_mul, ascPochhammer_eval_one]
  rw [chudnovskyGaussCoeff]
  have hn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  field_simp [hn]
  rw [mul_pow]
  ring

lemma chudnovskyHypergeomArgument :
    1728 * z0 = -(53360 : ℝ)⁻¹ ^ 3 := by
  unfold z0
  norm_num

theorem chudnovskyGaussF_z0_eq_ordinaryHypergeometric :
    chudnovskyGaussF z0 =
      ₂F₁ (1 / 12 : ℝ) (5 / 12 : ℝ) 1 (-((53360 : ℝ)⁻¹ ^ 3)) := by
  rw [chudnovskyGaussF_eq_ordinaryHypergeometric, chudnovskyHypergeomArgument]

end Submission.Helpers
