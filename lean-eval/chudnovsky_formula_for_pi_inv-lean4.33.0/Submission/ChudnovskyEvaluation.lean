import Submission.Helpers
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

namespace Submission.Helpers

open Nat FormalMultilinearSeries
open scoped Real NNReal

noncomputable abbrev z0 : ℝ := -((640320 : ℝ) ^ 3)⁻¹

noncomputable def chudnovskyCoreCoeff (n : ℕ) : ℝ :=
  ((6 * n)! : ℝ) / (((3 * n)! : ℝ) * ((n)! : ℝ) ^ 3)

lemma chudnovskyCoreCoeff_nonneg (n : ℕ) : 0 ≤ chudnovskyCoreCoeff n := by
  unfold chudnovskyCoreCoeff
  positivity

lemma chudnovskyCoreCoeff_le_two_pow (n : ℕ) :
    chudnovskyCoreCoeff n ≤ (2 : ℝ) ^ (11 * n) := by
  simpa [chudnovskyCoreCoeff] using factorial_ratio_le_two_pow n

lemma chudnovskyCoreCoeff_succ (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ 3 * chudnovskyCoreCoeff (n + 1) =
      24 * (2 * (n : ℝ) + 1) * (6 * (n : ℝ) + 1) * (6 * (n : ℝ) + 5) *
        chudnovskyCoreCoeff n := by
  simp only [chudnovskyCoreCoeff, Nat.mul_add, Nat.mul_one, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

noncomputable abbrev chudnovskyCorePowerSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ chudnovskyCoreCoeff

lemma summable_corePowerSeries_norm_radiusLower :
    Summable fun n : ℕ => ‖chudnovskyCorePowerSeries n‖ * ((1 / 4096 : ℝ≥0) : ℝ) ^ n := by
  refine Summable.of_nonneg_of_le
    (f := fun n : ℕ => ((1 : ℝ) / 2) ^ n)
    (g := fun n : ℕ => ‖chudnovskyCorePowerSeries n‖ * ((1 / 4096 : ℝ≥0) : ℝ) ^ n)
    (fun n => by positivity) ?_ ?_
  · intro n
    rw [FormalMultilinearSeries.ofScalars_norm]
    rw [Real.norm_eq_abs, abs_of_nonneg (chudnovskyCoreCoeff_nonneg n)]
    calc
      chudnovskyCoreCoeff n * ((1 / 4096 : ℝ≥0) : ℝ) ^ n
          ≤ (2 : ℝ) ^ (11 * n) * ((1 / 4096 : ℝ≥0) : ℝ) ^ n := by
            gcongr
            exact chudnovskyCoreCoeff_le_two_pow n
      _ = ((1 : ℝ) / 2) ^ n := by
            rw [show ((1 / 4096 : ℝ≥0) : ℝ) = ((1 : ℝ) / 2) ^ 12 by norm_num]
            rw [← pow_mul ((1 : ℝ) / 2) 12 n]
            have hpow :
                (2 : ℝ) ^ (12 * n) = (2 : ℝ) ^ (11 * n) * (2 : ℝ) ^ n := by
              rw [← pow_add]
              congr 1
              omega
            rw [div_pow, hpow]
            field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
            rw [← mul_pow]
            norm_num
  · exact summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 : ℝ) / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)

lemma chudnovskyCorePowerSeries_radiusLower_le :
    ((1 / 4096 : ℝ≥0) : ENNReal) ≤ chudnovskyCorePowerSeries.radius := by
  exact FormalMultilinearSeries.le_radius_of_summable_norm
    (r := (1 / 4096 : ℝ≥0)) chudnovskyCorePowerSeries
    summable_corePowerSeries_norm_radiusLower

lemma chudnovskyCorePowerSeries_radius_pos : 0 < chudnovskyCorePowerSeries.radius := by
  exact lt_of_lt_of_le (by norm_num : (0 : ENNReal) < ((1 / 4096 : ℝ≥0) : ENNReal))
    chudnovskyCorePowerSeries_radiusLower_le

noncomputable def chudnovskyF : ℝ → ℝ :=
  chudnovskyCorePowerSeries.sum

lemma z0_nnnorm_lt_radiusLower :
    (‖z0‖₊ : ENNReal) < ((1 / 4096 : ℝ≥0) : ENNReal) := by
  unfold z0
  norm_num [Real.nnnorm_of_nonneg]

lemma z0_nnnorm_lt_corePowerSeries_radius :
    (‖z0‖₊ : ENNReal) < chudnovskyCorePowerSeries.radius :=
  lt_of_lt_of_le z0_nnnorm_lt_radiusLower chudnovskyCorePowerSeries_radiusLower_le

theorem chudnovskyF_hasFPowerSeriesOnBall :
    HasFPowerSeriesOnBall chudnovskyF chudnovskyCorePowerSeries 0
      chudnovskyCorePowerSeries.radius := by
  simpa [chudnovskyF] using
    (FormalMultilinearSeries.hasFPowerSeriesOnBall chudnovskyCorePowerSeries
      chudnovskyCorePowerSeries_radius_pos)

theorem differentiableAt_chudnovskyF_z0 : DifferentiableAt ℝ chudnovskyF z0 := by
  simpa using
    (chudnovskyF_hasFPowerSeriesOnBall.hasFDerivAt
      z0_nnnorm_lt_corePowerSeries_radius).differentiableAt

theorem chudnovskyF_eq_tsum (x : ℝ) :
    chudnovskyF x = ∑' n : ℕ, chudnovskyCoreCoeff n * x ^ n := by
  simpa [chudnovskyF, chudnovskyCorePowerSeries, FormalMultilinearSeries.ofScalarsSum,
    smul_eq_mul] using
    (FormalMultilinearSeries.ofScalars_sum_eq (E := ℝ) (c := chudnovskyCoreCoeff) x)

noncomputable def chudnovskyCoreTerm (n : ℕ) : ℝ :=
  chudnovskyCoreCoeff n * (545140134 * (n : ℝ) + 13591409) * z0 ^ n

lemma z0_pow_eq (n : ℕ) :
    z0 ^ n = (-1 : ℝ) ^ n / (640320 : ℝ) ^ (3 * n) := by
  unfold z0
  rw [neg_eq_neg_one_mul, mul_pow, inv_pow, ← pow_mul]
  ring

lemma chudnovskyTerm_eq_coreTerm (n : ℕ) :
    ((chudnovskyTerm n : ℚ) : ℝ) = chudnovskyCoreTerm n := by
  rw [chudnovskyTerm_cast, chudnovskyCoreTerm, z0_pow_eq]
  unfold chudnovskyCoreCoeff
  have hden₁ : (((3 * n)! : ℝ) * ((n)! : ℝ) ^ 3) ≠ 0 := by positivity
  have hden₂ : (640320 : ℝ) ^ (3 * n) ≠ 0 := by positivity
  field_simp [hden₁, hden₂]

lemma summable_chudnovskyCoreTerm : Summable chudnovskyCoreTerm := by
  simpa [chudnovskyTerm_eq_coreTerm] using summable_chudnovskyTerm_real

theorem chudnovsky_tsum_eq_core :
    (∑' n : ℕ, (chudnovskyTerm n : ℝ)) = ∑' n : ℕ, chudnovskyCoreTerm n := by
  exact tsum_congr fun n => chudnovskyTerm_eq_coreTerm n

theorem chudnovskySum_eq_scaled_core :
    chudnovskySum = 12 / (640320 : ℝ) ^ (3 / 2 : ℝ) * ∑' n : ℕ, chudnovskyCoreTerm n := by
  rw [chudnovskySum, chudnovsky_tsum_eq_core]

lemma hasSum_chudnovskyCoreCoeff_z0 :
    HasSum (fun n : ℕ ↦ chudnovskyCoreCoeff n * z0 ^ n) (chudnovskyF z0) := by
  simpa [chudnovskyCorePowerSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    mul_comm]
    using chudnovskyF_hasFPowerSeriesOnBall.hasSum
      (mem_eball_zero_iff.2 z0_nnnorm_lt_corePowerSeries_radius)

lemma hasSum_chudnovskyCoreCoeff_weighted_z0 :
    HasSum (fun n : ℕ ↦ (n : ℝ) * chudnovskyCoreCoeff n * z0 ^ n)
      (z0 * deriv chudnovskyF z0) := by
  have hderiv := chudnovskyF_hasFPowerSeriesOnBall.fderiv.hasSum
    (mem_eball_zero_iff.2 z0_nnnorm_lt_corePowerSeries_radius)
  have heval := hderiv.mapL (ContinuousLinearMap.apply ℝ ℝ z0)
  have heval' :
      HasSum
        (fun n : ℕ ↦ chudnovskyCorePowerSeries.derivSeries n (fun _ ↦ z0) z0)
        ((fderiv ℝ chudnovskyF z0) z0) := by
    simpa only [zero_add, ContinuousLinearMap.apply_apply] using heval
  have hterm (n : ℕ) :
      chudnovskyCorePowerSeries.derivSeries n (fun _ ↦ z0) z0 =
        ((n + 1 : ℕ) : ℝ) * chudnovskyCoreCoeff (n + 1) * z0 ^ (n + 1) := by
    rw [FormalMultilinearSeries.derivSeries_apply_diag]
    simp only [chudnovskyCorePowerSeries, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hshift :
      HasSum
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * chudnovskyCoreCoeff (n + 1) * z0 ^ (n + 1))
        (z0 * deriv chudnovskyF z0) := by
    have hshift' :
        HasSum
          (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * chudnovskyCoreCoeff (n + 1) * z0 ^ (n + 1))
          ((fderiv ℝ chudnovskyF z0) z0) :=
      HasSum.congr_fun heval' fun n ↦ (hterm n).symm
    convert hshift' using 1
    rw [fderiv_eq_deriv_mul]
    ring
  rw [← hasSum_nat_add_iff' 1]
  simpa using hshift

lemma hasSum_chudnovskyCoreTerm :
    HasSum chudnovskyCoreTerm
      (545140134 * (z0 * deriv chudnovskyF z0) + 13591409 * chudnovskyF z0) := by
  have h := (hasSum_chudnovskyCoreCoeff_weighted_z0.mul_left 545140134).add
    (hasSum_chudnovskyCoreCoeff_z0.mul_left 13591409)
  exact HasSum.congr_fun h fun n ↦ by
    simp only [chudnovskyCoreTerm]
    ring

theorem chudnovskySum_eq_value_deriv :
    chudnovskySum =
      12 / (640320 : ℝ) ^ (3 / 2 : ℝ) *
        (545140134 * (z0 * deriv chudnovskyF z0) + 13591409 * chudnovskyF z0) := by
  rw [chudnovskySum_eq_scaled_core, hasSum_chudnovskyCoreTerm.tsum_eq]

lemma chudnovskyConstants_linear :
    (6 : ℝ) * 13591409 + 724 * 640320 = 545140134 := by
  norm_num

lemma chudnovskyConstants_quadratic :
    ((12 : ℝ) * 545140134) ^ 2 = 163 * ((640320 : ℝ) ^ 3 + 1728) := by
  norm_num

theorem chudnovskySum_eq_modularCore :
    chudnovskySum =
      2 * 545140134 / (640320 : ℝ) ^ (3 / 2 : ℝ) *
        (6 * (z0 * deriv chudnovskyF z0) + chudnovskyF z0 -
          (724 * 640320 / 545140134 : ℝ) * chudnovskyF z0) := by
  rw [chudnovskySum_eq_value_deriv]
  field_simp
  ring

noncomputable abbrev chudnovskyMomentRatio : ℝ := (2 : ℝ) ^ 11 * ‖z0‖

lemma chudnovskyMomentRatio_nonneg : 0 ≤ chudnovskyMomentRatio := by
  unfold chudnovskyMomentRatio
  positivity

lemma chudnovskyMomentRatio_lt_one : chudnovskyMomentRatio < 1 := by
  unfold chudnovskyMomentRatio z0
  norm_num [Real.norm_eq_abs]

lemma summable_chudnovskyMoment (k : ℕ) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ k * chudnovskyCoreCoeff n * z0 ^ n := by
  have hrnorm : ‖chudnovskyMomentRatio‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg chudnovskyMomentRatio_nonneg]
    exact chudnovskyMomentRatio_lt_one
  have hmajorant :
      Summable fun n : ℕ ↦ (n : ℝ) ^ k * chudnovskyMomentRatio ^ n := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) k hrnorm)
  refine Summable.of_norm_bounded hmajorant ?_
  intro n
  simp only [norm_mul, norm_pow, norm_natCast,
    Real.norm_of_nonneg (chudnovskyCoreCoeff_nonneg n)]
  calc
    (n : ℝ) ^ k * chudnovskyCoreCoeff n * ‖z0‖ ^ n ≤
        (n : ℝ) ^ k * (2 : ℝ) ^ (11 * n) * ‖z0‖ ^ n := by
      gcongr
      exact chudnovskyCoreCoeff_le_two_pow n
    _ = (n : ℝ) ^ k * chudnovskyMomentRatio ^ n := by
      rw [chudnovskyMomentRatio, mul_pow, ← pow_mul]
      ring

noncomputable def chudnovskyMoment (k : ℕ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ k * chudnovskyCoreCoeff n * z0 ^ n

lemma chudnovskyMoment_zero : chudnovskyMoment 0 = chudnovskyF z0 := by
  simpa [chudnovskyMoment] using hasSum_chudnovskyCoreCoeff_z0.tsum_eq

lemma chudnovskyMoment_one :
    chudnovskyMoment 1 = z0 * deriv chudnovskyF z0 := by
  simpa [chudnovskyMoment] using hasSum_chudnovskyCoreCoeff_weighted_z0.tsum_eq

lemma chudnovskyMoment_picardFuchs :
    chudnovskyMoment 3 =
      24 * z0 *
        (72 * chudnovskyMoment 3 + 108 * chudnovskyMoment 2 +
          46 * chudnovskyMoment 1 + 5 * chudnovskyMoment 0) := by
  have hshift :
      HasSum
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 3 * chudnovskyCoreCoeff (n + 1) * z0 ^ (n + 1))
        (chudnovskyMoment 3) := by
    have h := (summable_chudnovskyMoment 3).hasSum
    rw [chudnovskyMoment]
    simpa using (hasSum_nat_add_iff' 1).2 h
  have hpoly :
      HasSum
        (fun n : ℕ ↦
          24 * z0 *
            (72 * ((n : ℝ) ^ 3 * chudnovskyCoreCoeff n * z0 ^ n) +
              108 * ((n : ℝ) ^ 2 * chudnovskyCoreCoeff n * z0 ^ n) +
              46 * ((n : ℝ) ^ 1 * chudnovskyCoreCoeff n * z0 ^ n) +
              5 * ((n : ℝ) ^ 0 * chudnovskyCoreCoeff n * z0 ^ n)))
        (24 * z0 *
          (72 * chudnovskyMoment 3 + 108 * chudnovskyMoment 2 +
            46 * chudnovskyMoment 1 + 5 * chudnovskyMoment 0)) := by
    have h3 := (summable_chudnovskyMoment 3).hasSum.mul_left 72
    have h2 := (summable_chudnovskyMoment 2).hasSum.mul_left 108
    have h1 := (summable_chudnovskyMoment 1).hasSum.mul_left 46
    have h0 := (summable_chudnovskyMoment 0).hasSum.mul_left 5
    simpa [chudnovskyMoment, mul_add, add_assoc] using
      (((h3.add h2).add h1).add h0).mul_left (24 * z0)
  apply hshift.unique
  exact HasSum.congr_fun hpoly fun n ↦ by
    rw [show z0 ^ (n + 1) = z0 ^ n * z0 by rw [pow_succ], chudnovskyCoreCoeff_succ]
    ring

noncomputable def chudnovskyHypergeomCoeff (n : ℕ) : ℝ :=
  1728 ^ n * (ascPochhammer ℝ n).eval (1 / 6 : ℝ) *
    (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
      (ascPochhammer ℝ n).eval (5 / 6 : ℝ) / ((Nat.factorial n : ℝ) ^ 3)

lemma chudnovskyHypergeomCoeff_succ (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ 3 * chudnovskyHypergeomCoeff (n + 1) =
      24 * (2 * (n : ℝ) + 1) * (6 * (n : ℝ) + 1) * (6 * (n : ℝ) + 5) *
        chudnovskyHypergeomCoeff n := by
  simp only [chudnovskyHypergeomCoeff, pow_succ, ascPochhammer_succ_eval,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : ((Nat.factorial n : ℝ) ^ 3) ≠ 0 := by positivity
  have hns : ((((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ)) ^ 3) ≠ 0 := by positivity
  field_simp [hn, hns]
  ring

lemma chudnovskyCoreCoeff_eq_hypergeomCoeff (n : ℕ) :
    chudnovskyCoreCoeff n = chudnovskyHypergeomCoeff n := by
  induction n with
  | zero => norm_num [chudnovskyCoreCoeff, chudnovskyHypergeomCoeff, ascPochhammer_zero]
  | succ n ih =>
      have hn : (((n + 1 : ℕ) : ℝ) ^ 3) ≠ 0 := by positivity
      apply mul_left_cancel₀ hn
      rw [chudnovskyCoreCoeff_succ, chudnovskyHypergeomCoeff_succ, ih]

end Submission.Helpers
