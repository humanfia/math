import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_simple_root.ParameterRayInitial

open Submission.Obl.attachment_periodic_access_height
open Submission.Obl.localized_attachment_simple_root

/-! Uniform initial ray estimates at external modulus eight. -/

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low

lemma norm_iterate_le_seven_pow {c z : ℂ} (hc : ‖c‖ ≤ 2) (hz : ‖z‖ ≤ 6) (n : ℕ) :
    ‖(Tantibar c)^[n] z‖ + 1 ≤ (7 : ℝ) ^ ((2 : ℕ) ^ n) := by
  induction n with
  | zero => simpa using (show ‖z‖ + 1 ≤ (7 : ℝ) by linarith)
  | succ n ih =>
    have he : 0 < (2 : ℕ) ^ n := by positivity
    have hP : (2 : ℝ) ≤ 7 ^ ((2 : ℕ) ^ n) := by
      calc
        (2 : ℝ) ≤ 7 ^ (1 : ℕ) := by norm_num
        _ ≤ 7 ^ ((2 : ℕ) ^ n) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hs : ‖(Tantibar c)^[n] z‖ ^ 2 ≤ ((7 : ℝ) ^ ((2 : ℕ) ^ n) - 1) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    have hh := norm_tantibar_le c ((Tantibar c)^[n] z)
    nlinarith

lemma green_le_log_seven {c z : ℂ} (hc : ‖c‖ ≤ 2) (hz : ‖z‖ ≤ 6) :
    green c z ≤ Real.log 7 := by
  apply le_of_tendsto' (tendsto_greenApprox c z)
  intro n
  have hb := norm_iterate_le_seven_pow hc hz n
  have he : 0 < (2 : ℕ) ^ n := by positivity
  have hP : (1 : ℝ) ≤ 7 ^ ((2 : ℕ) ^ n) := one_le_pow₀ (by norm_num)
  have hmax : max 1 ‖(Tantibar c)^[n] z‖ ≤ (7 : ℝ) ^ ((2 : ℕ) ^ n) :=
    max_le hP (by linarith)
  have hh := Real.log_le_log (by positivity : (0 : ℝ) < max 1 ‖(Tantibar c)^[n] z‖) hmax
  rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at hh
  unfold greenApprox
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
  nlinarith only [hh]

lemma bpt_sub_rpt_le_two_of_eight {c : ℂ} (hc : c ∈ Mandelbar) {u θ : ℝ} (hu : 0 < u)
    (hlarge : 8 ≤ Real.exp u) : ‖bpt c u θ - rpt u θ‖ ≤ 2 := by
  have hc2 : ‖c‖ ≤ 2 := by
    simpa only [mem_closedBall, dist_zero_right] using mandelbar_subset_closedBall hc
  have hg := green_bpt hc hu θ
  have hz : escR c < ‖bpt c u θ‖ := by
    by_contra h
    have hz6 : ‖bpt c u θ‖ ≤ 6 := (le_of_not_gt h).trans (by unfold escR; linarith)
    have hh := Real.exp_le_exp.mpr (green_le_log_seven hc2 hz6)
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 7), hg] at hh
    linarith
  have hb := norm_bott_sub_le hc hz
  have hcoord : bott c (bpt c u θ) = rpt u θ := by
    rw [← bchart_apply, bchart_bpt hc hu θ]
  rw [hcoord, norm_sub_rev] at hb
  refine hb.trans ?_
  rw [div_le_iff₀ ((escR_pos c).trans hz)]
  unfold escR at hz
  linarith

lemma bpt_radial_disk_of_eight {c : ℂ} (hc : c ∈ Mandelbar) {u R : ℝ} (hR : 8 ≤ R)
    (hu : Real.exp u = R) (j : Fin 10) :
    ‖bpt c u (traceAngle j) - (R : ℂ) * (traceUnit j).center‖ ≤ 2 + R / 1000 := by
  have hu0 : 0 < u := by
    have : Real.exp 0 < Real.exp u := by rw [Real.exp_zero, hu]; linarith
    exact Real.exp_lt_exp.mp this
  have h1 := bpt_sub_rpt_le_two_of_eight hc (θ := traceAngle j) hu0 (hu ▸ hR)
  have h2 := norm_rpt_sub_scaled_unit_le hu (by linarith : 0 ≤ R)
    (by simp : |R - R| ≤ 0) (trace_unit_error j)
  have h := norm_sub_le_norm_sub_add_norm_sub (bpt c u (traceAngle j))
    (rpt u (traceAngle j)) ((R : ℂ) * (traceUnit j).center)
  linarith

lemma bpt_annular_disk_of_eight {c : ℂ} (hc : c ∈ Mandelbar) {u R : ℝ} (hR : 8 ≤ R)
    (hu : R ≤ Real.exp u ∧ Real.exp u ≤ 2 * R) (j : Fin 10) :
    ‖bpt c u (traceAngle j) - ((3 * R / 2 : ℝ) : ℂ) * (traceUnit j).center‖ ≤
      R / 2 + 2 + 3 * R / 2000 := by
  have hu0 : 0 < u := by
    have : Real.exp 0 < Real.exp u := by rw [Real.exp_zero]; linarith [hu.1]
    exact Real.exp_lt_exp.mp this
  have h1 := bpt_sub_rpt_le_two_of_eight hc (θ := traceAngle j) hu0 (hR.trans hu.1)
  have hd : |Real.exp u - 3 * R / 2| ≤ R / 2 := by
    rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
  have h2 := norm_rpt_sub_scaled_unit_le (u := u) rfl (by linarith : 0 ≤ 3 * R / 2)
    hd (trace_unit_error j)
  have h := norm_sub_le_norm_sub_add_norm_sub (bpt c u (traceAngle j))
    (rpt u (traceAngle j)) (((3 * R / 2 : ℝ) : ℂ) * (traceUnit j).center)
  linarith

end Submission.Obl.characteristic_ray_cover_first_quadrant_low
