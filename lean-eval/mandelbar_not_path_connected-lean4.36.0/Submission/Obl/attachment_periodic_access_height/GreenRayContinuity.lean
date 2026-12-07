import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.Green
import Submission.Obl.attachment_periodic_access_height.RayContinuity

/-!
# Continuity of rays from the canonical Green function

The Green-function estimate itself bounds inverse images. Consequently the
nearby-ray continuity theorem needs no additional uniform normalization at
infinity once the coordinate family respects the Green function.
-/

open Set Filter Topology Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

/-- Bounded Green sublevels over bounded parameter sets are bounded in the
dynamical plane, with an explicit common bound. -/
theorem green_sublevel_norm_bound {c z : ℂ} {C H : ℝ}
    (hc : ‖c‖ ≤ C) (hz : green c z ≤ H) :
    ‖z‖ ≤ max (2 * C + 2) (Real.exp (H + 1)) := by
  by_cases hesc : escR c ≤ ‖z‖
  · have hlog : Real.log ‖z‖ ≤ H + 1 := by
      have hh := (abs_le.mp (abs_green_sub_log_le hesc)).1
      linarith
    have hzpos : 0 < ‖z‖ := (escR_pos c).trans_le hesc
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hzpos] at hexp
    exact hexp.trans (le_max_right _ _)
  · have hcz : ‖z‖ ≤ 2 * C + 2 := by
      have hh : ‖z‖ < 2 * ‖c‖ + 2 := lt_of_not_ge hesc
      linarith
    exact hcz.trans (le_max_left _ _)

theorem green_family_symm_bounded (b : ℂ → OpenPartialHomeomorph ℂ ℂ)
    (henergy : ∀ c, ∀ z ∈ (b c).source, green c z = Real.log ‖b c z‖)
    (htarget0 : ∀ c, ∀ w ∈ (b c).target, w ≠ 0)
    {c w : ℂ} {C X : ℝ} (hc : ‖c‖ ≤ C) (hw : w ∈ (b c).target) (hwX : ‖w‖ ≤ X) :
    ‖(b c).symm w‖ ≤ max (2 * C + 2) (Real.exp (Real.log (max 1 X) + 1)) := by
  apply green_sublevel_norm_bound hc
  rw [henergy _ _ ((b c).map_target hw), (b c).right_inv hw]
  exact Real.log_le_log (norm_pos_iff.mpr (htarget0 c w hw))
    (hwX.trans (le_max_right _ _))

/-- The canonical Green function supplies the inverse compactness condition
without any separate normalization estimate for the family. -/
theorem green_inverse_family_continuousOn (b : ℂ → OpenPartialHomeomorph ℂ ℂ)
    (hsource : ∀ c, (b c).source = {z | green c 0 < green c z})
    (hF : ContinuousOn (fun p : ℂ × ℂ => b p.1 p.2)
      {p | green p.1 0 < green p.1 p.2})
    (henergy : ∀ c, ∀ z ∈ (b c).source, green c z = Real.log ‖b c z‖)
    (htarget0 : ∀ c, ∀ w ∈ (b c).target, w ≠ 0) :
    ContinuousOn (fun p : ℂ × ℂ => (b p.1).symm p.2)
      {p | p.2 ∈ (b p.1).target} := by
  apply inverse_family_continuousOn b continuous_green
    (continuous_green.comp (continuous_id.prodMk continuous_const)) hsource hF henergy htarget0
  intro p _
  refine ⟨max (2 * (‖p.1‖ + 1) + 2)
    (Real.exp (Real.log (max 1 (‖p.2‖ + 1)) + 1)), ?_⟩
  have hc : ∀ᶠ q : ℂ × ℂ in 𝓝 p, ‖q.1‖ < ‖p.1‖ + 1 :=
    continuous_fst.continuousAt.norm (gt_mem_nhds (by linarith : ‖p.1‖ < ‖p.1‖ + 1))
  have hw : ∀ᶠ q : ℂ × ℂ in 𝓝 p, ‖q.2‖ < ‖p.2‖ + 1 :=
    continuous_snd.continuousAt.norm (gt_mem_nhds (by linarith : ‖p.2‖ < ‖p.2‖ + 1))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hc, nhdsWithin_le_nhds hw]
    with q hq hcq hwq
  exact green_family_symm_bounded b henergy htarget0 hcq.le hq hwq.le

/-- Once a jointly continuous Böttcher family on the critical Green
superlevel exists, its rays converge uniformly on compact time sets at every
Mandelbar parameter. This includes approach through escaping parameters. -/
theorem green_family_ray_tendstoUniformlyOn (b : ℂ → OpenPartialHomeomorph ℂ ℂ)
    (hsource : ∀ c, (b c).source = {z | green c 0 < green c z})
    (htarget : ∀ c, (b c).target = {w : ℂ | Real.exp (green c 0) < ‖w‖})
    (hF : ContinuousOn (fun p : ℂ × ℂ => b p.1 p.2)
      {p | green p.1 0 < green p.1 p.2})
    (henergy : ∀ c, ∀ z ∈ (b c).source, green c z = Real.log ‖b c z‖)
    (k : ℤ) {c : ℂ} (hc : c ∈ Mandelbar) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun d => ray (b d) k) (ray (b c) k) (𝓝 c) K := by
  have hnz : ∀ c, ∀ w ∈ (b c).target, w ≠ 0 := by
    intro c w hw he
    rw [htarget] at hw
    have hepos := Real.exp_pos (green c 0)
    simp only [mem_ofPred_eq, he, norm_zero] at hw
    linarith
  exact family_ray_tendstoUniformlyOn b
    (continuous_green.comp (continuous_id.prodMk continuous_const)) htarget
    (green_inverse_family_continuousOn b hsource hF henergy hnz) k
    ((mem_mandelbar_iff_green c).mp hc) hK

end Submission.Obl.attachment_periodic_access_height
