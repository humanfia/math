import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.ParameterOuterInjective
import Submission.Obl.attachment_periodic_access_height.EscapingRayCoordinates
import Submission.Seed.Mandelbar.CW

/-!
# A quantitative starting estimate for marked dynamical rays

On a sufficiently large equipotential the canonical inverse Böttcher
coordinate differs from its radial model by less than two. This estimate
starts finite disk certificates without an asymptotic numerical assumption.
-/

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

lemma ball_rrad_subset_rdom_of_mem {c : ℂ} (hc : c ∈ Mandelbar) :
    ball (0 : ℂ) (rrad c) ⊆ rdom c := by
  intro u hu
  by_cases h0 : u = 0
  · exact Or.inl h0
  · refine Or.inr ⟨h0, ?_⟩
    rw [(mem_mandelbar_iff_green c).mp hc]
    apply green_pos_of_escR_le
    rw [norm_inv]
    have hu' := mem_ball_zero_iff.mp hu
    unfold rrad at hu'
    exact (lt_inv_comm₀ (norm_pos_iff.mpr h0) (escR_pos c)).mp hu' |>.le

lemma rkappa_eq_on_ball_of_mem {c : ℂ} (hc : c ∈ Mandelbar) :
    EqOn (rkappa c) (fun u => Complex.exp (-rsum c u)) (ball 0 (rrad c)) := by
  have hb : Real.exp (-(-Real.log (rrad c))) = rrad c := by
    rw [neg_neg, Real.exp_log (rrad_pos c)]
  have h1 := rbase (c := c) (t := -Real.log (rrad c)) (by rw [hb])
  rw [hb] at h1
  exact ((rbott_rkappa c).mono (ball_rrad_subset_rdom_of_mem hc) isOpen_ball
    (convex_ball _ _).isPreconnected (mem_ball_self (rrad_pos c))).eqOn h1

lemma bott_eq_mul_exp_rsum {c z : ℂ} (hc : c ∈ Mandelbar)
    (hz : escR c < ‖z‖) : bott c z = z * Complex.exp (rsum c z⁻¹) := by
  have hzi : z⁻¹ ∈ ball (0 : ℂ) (rrad c) := by
    rw [mem_ball_zero_iff, norm_inv, rrad]
    exact inv_strictAnti₀ (escR_pos c) hz
  rw [bott_eq_mul_inv_rkappa, rkappa_eq_on_ball_of_mem hc hzi]
  simp only [Complex.exp_neg, inv_inv]

lemma norm_bott_sub_le {c z : ℂ} (hc : c ∈ Mandelbar)
    (hz : escR c < ‖z‖) : ‖bott c z - z‖ ≤ 4 * ‖c‖ / ‖z‖ := by
  have hz0 : 0 < ‖z‖ := (escR_pos c).trans hz
  have hzi : ‖z⁻¹‖ ≤ rrad c := by
    rw [norm_inv, rrad]
    exact (inv_strictAnti₀ (escR_pos c) hz).le
  have hsum := norm_rsum_le hzi
  have hsum1 : ‖rsum c z⁻¹‖ ≤ 1 := by
    have := norm_param_mul_sq_le hzi
    linarith
  have h := norm_cexp_sub_one_le hsum1
  rw [bott_eq_mul_exp_rsum hc hz,
    show z * Complex.exp (rsum c z⁻¹) - z =
      z * (Complex.exp (rsum c z⁻¹) - 1) by ring, norm_mul]
  calc
    _ ≤ ‖z‖ * (4 * (‖c‖ * ‖z⁻¹‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hz0.le
    _ = 4 * ‖c‖ / ‖z‖ := by rw [norm_inv]; field_simp

lemma green_le_of_norm_le {c z : ℂ} (hz : ‖z‖ ≤ escR c) :
    green c z ≤ Real.log (escR c) + greenConst c := by
  rcases hz.eq_or_lt with he | hl
  · have hg := abs_green_sub_log_le he.ge
    rw [he, abs_le] at hg
    have hconst : 1 ≤ greenConst c := by
      unfold greenConst
      linarith [log_escR_nonneg c, log_two_escR_sq_nonneg c]
    linarith [hg.2]
  · exact green_le_of_norm_lt hl

lemma exp_green_small_norm {c z : ℂ} (hc : ‖c‖ ≤ 3 / 2)
    (hz : ‖z‖ ≤ escR c) : Real.exp (green c z) < 4096 := by
  have hR : escR c ≤ 5 := by unfold escR; linarith
  have hR0 := escR_pos c
  have hg := Real.exp_le_exp.mpr (green_le_of_norm_le hz)
  have he : Real.exp (Real.log (escR c) + greenConst c) =
      2 * Real.exp 1 * escR c ^ 4 := by
    unfold greenConst
    rw [Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_log hR0, Real.exp_log (by positivity : 0 < 2 * escR c ^ 2)]
    ring
  rw [he] at hg
  have hpow : escR c ^ 4 ≤ 5 ^ 4 := by gcongr
  have hbound : 2 * Real.exp 1 * escR c ^ 4 < 6 * (5 : ℝ) ^ 4 := by
    calc
      _ ≤ 2 * Real.exp 1 * 5 ^ 4 := by gcongr
      _ < 6 * 5 ^ 4 := by nlinarith [Real.exp_one_lt_three]
  norm_num at hbound
  linarith

/-- A uniform estimate, valid at every angle of the large marked rays. -/
theorem marked_bpt_sub_rpt_le_two {u θ : ℝ} (hu : 0 < u)
    (hlarge : 4096 ≤ Real.exp u) : ‖bpt cW u θ - rpt u θ‖ ≤ 2 := by
  have hc : ‖cW‖ ≤ 3 / 2 :=
    norm_le_of_sq_le (by norm_num) (by norm_num [cW_re, cW_im])
  have hg := green_bpt cW_mem_mandelbar hu θ
  have hz : escR cW < ‖bpt cW u θ‖ := by
    by_contra h
    have := exp_green_small_norm hc (le_of_not_gt h)
    rw [hg] at this
    linarith
  have hb := norm_bott_sub_le cW_mem_mandelbar hz
  have hcoord : bott cW (bpt cW u θ) = rpt u θ := by
    rw [← bchart_apply, bchart_bpt cW_mem_mandelbar hu θ]
  rw [hcoord, norm_sub_rev] at hb
  refine hb.trans ?_
  rw [div_le_iff₀ ((escR_pos cW).trans hz)]
  unfold escR at hz
  linarith

end Submission.Obl.attachment_periodic_access_height
