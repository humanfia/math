import Submission.Obl.Surgery__stationaryMeridianMoment.Radial
import Submission.Lib.SurgeryVertex

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Cap

open Submission.Lib.SurgeryVertex Set Metric Filter
open scoped ContDiff Topology

noncomputable section

def south : V := WithLp.toLp 2 ((0 : ℂ),(-1 : ℝ))

def patch (w : ℂ) : V :=
  WithLp.toLp 2 ((Radial.plane w).1,-(Radial.plane w).2)

theorem smooth_patch : ContDiff ℝ ∞ patch :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm.contDiff.comp
    (Radial.smooth_plane.fst.prodMk Radial.smooth_plane.snd.neg)

theorem norm_patch (w : ℂ) : ‖patch w‖ = 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (patch w)
  change ‖patch w‖^2 = ‖(Radial.plane w).1‖^2 + ‖-(Radial.plane w).2‖^2 at h
  rw [norm_neg, Real.norm_eq_abs, sq_abs, Radial.plane_unit] at h
  nlinarith [norm_nonneg (patch w)]

theorem patch_outer {w : ℂ} (h : 1/4 ≤ ‖w‖) : patch w = south := by
  rw [patch,Radial.plane_outer h]; rfl

theorem norm_south : ‖south‖ = 1 := by
  calc
    _ = ‖(-1:ℝ)‖ := WithLp.norm_toLp_snd 2 ℂ ℝ _
    _ = _ := by norm_num

/-- A unit direction on the positive half-space. Its two coordinates in
the transverse plane are the slopes of the ray. -/
def direction (L : ℝ) (v : V) : V :=
  if 0 < v.snd then patch ((L/v.snd) • v.fst) else south

theorem norm_direction (L : ℝ) (v : V) : ‖direction L v‖ = 1 := by
  unfold direction
  split
  · exact norm_patch _
  · exact norm_south

theorem flat {L : ℝ} (hL : 0 < L) {v : V} (h : v.snd ≤ 4*L*‖v.fst‖) :
    direction L v = south := by
  unfold direction
  split_ifs with hv
  · apply patch_outer
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hL hv)]
    rw [div_mul_eq_mul_div,le_div_iff₀ hv]
    linarith
  · rfl

theorem smooth_direction {L : ℝ} (hL : 0 < L) {v : V} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (direction L) v := by
  have hf : ContDiff ℝ ∞ (fun x : V ↦ x.fst) := (WithLp.fstL 2 ℝ ℂ ℝ).contDiff
  have hs : ContDiff ℝ ∞ (fun x : V ↦ x.snd) := (WithLp.sndL 2 ℝ ℂ ℝ).contDiff
  by_cases h : 0 < v.snd
  · have he : direction L =ᶠ[𝓝 v] fun y ↦ patch ((L/y.snd) • y.fst) := by
      filter_upwards [(WithLp.continuous_snd 2 ℂ ℝ).continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact ite_eq_left hy
    exact (smooth_patch.contDiffAt.comp v
      ((contDiffAt_const.div hs.contDiffAt h.ne').smul hf.contDiffAt)).congr_of_eventuallyEq he
  · have pos : v.snd < 4*L*‖v.fst‖ := by
      rcases lt_or_eq_of_le (le_of_not_gt h) with hn | hn
      · exact hn.trans_le (by positivity)
      · rw [hn]
        have hfst : v.fst ≠ 0 := fun he ↦ hv ((WithLp.equiv 2 _).injective (Prod.ext he hn))
        positivity
    have he : direction L =ᶠ[𝓝 v] fun _ ↦ south := by
      filter_upwards [Filter.Tendsto.eventually_lt ((WithLp.continuous_snd 2 ℂ ℝ).continuousAt)
        ((continuous_const.mul (WithLp.continuous_fst 2 ℂ ℝ).norm).continuousAt) pos] with y hy
      exact flat hL hy.le
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem chord_ne {L : ℝ} (hL : 0 < L) {v : V} (hv : v ≠ 0) {s : ℝ} (hs : s ∈ Icc 0 1) :
    (1-s) • v + s • direction L v ≠ 0 := by
  rcases lt_or_eq_of_le hs.2 with h | rfl
  · by_cases hz : v.fst = 0
    · have hn : v.snd ≠ 0 := fun he ↦ hv ((WithLp.equiv 2 _).injective (Prod.ext hz he))
      rcases lt_or_gt_of_ne hn with hl | hl
      · intro e
        have h₁ := congrArg WithLp.snd e
        change (1-s)*v.snd + s*(direction L v).snd = 0 at h₁
        rw [direction, ite_eq_right hl.not_gt] at h₁
        change (1-s)*v.snd + s*(-1) = 0 at h₁
        nlinarith [hs.1,mul_neg_of_pos_of_neg (sub_pos.mpr h) hl]
      · intro e
        have h₁ := congrArg WithLp.snd e
        change (1-s)*v.snd + s*(direction L v).snd = 0 at h₁
        rw [direction,ite_eq_left hl,hz,smul_zero,patch,Radial.plane_zero] at h₁
        change (1-s)*v.snd + s*(-(-1)) = 0 at h₁
        nlinarith [hs.1,mul_pos (sub_pos.mpr h) hl]
    · have hh : ∃ k : ℝ, 0 ≤ k ∧ (direction L v).fst = k • v.fst := by
        unfold direction
        split_ifs with hp
        · exact ⟨_,mul_nonneg (Radial.stretch_nonneg _) (div_nonneg hL.le hp.le),
            smul_smul _ _ _⟩
        · exact ⟨0,le_rfl,(zero_smul ℝ v.fst).symm⟩
      obtain ⟨k,hk,he⟩ := hh
      intro e
      have h₁ := congrArg WithLp.fst e
      change (1-s) • v.fst + s • (direction L v).fst = 0 at h₁
      rw [he,smul_smul,← add_smul] at h₁
      exact hz ((smul_eq_zero.mp h₁).resolve_left
        (add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg hs.1 hk)).ne')
  · simp only [sub_self,zero_smul,one_smul,zero_add]
    exact norm_ne_zero_iff.mp ((norm_direction L v).trans_ne one_ne_zero)

end
end Submission.Obl.Surgery__stationaryMeridianMoment.Cap
