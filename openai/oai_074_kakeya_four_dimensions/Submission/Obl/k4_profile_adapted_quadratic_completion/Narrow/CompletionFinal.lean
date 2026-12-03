import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.CompletionPowerCap
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ClassPinningBudget
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.PointWidth

/-! Supply the actual per-index constructor to the frozen quantifier closure. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
open MeasureTheory Set
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem completion_stage : CompletionStage := by
  intro d S η hd κ₁ ρ Ξ δ₀ u d₁ e m s hg hκ hκ1 hρ hρ1 hd₁ hd₁1 he he1 hprofile
    Mp Dp Mf Df Djet J hDjet hjet εOut εT1 ζ lam num Nout k σ p a H hp α ha hα hH hlight hσ data
  have hN : 2 ≤ d.N k := hd.1 k
  have hN1 : 1 ≤ d.N k := by linarith
  have hN0 : 0 < d.N k := by linarith
  have hL : 0 < d.L := hd.2.2.2.1
  have hΞ : 0 < Ξ := hg.2.1
  obtain ⟨hlam1,hσ1,hbase,hgap,hframeError⟩ :=
    num.geometric_budgets hd₁ hd₁1 hρ hρ1 hΞ hL hσ
  obtain ⟨hH1936,hHsafe,hmH,hC,hconst⟩ := completionEnvelope_bounds data.envelope
  have hκH : p.κ ≤ d.N k ^ lam := hp.slack_le.trans
    (Real.rpow_le_rpow_of_exponent_le hN1 hσ)
  have hαH : d.N k ^ α ≤ d.N k ^ lam :=
    Real.rpow_le_rpow_of_exponent_le hN1 data.alpha_envelope
  have hHN : d.N k ^ lam ≤ d.N k := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 hlam1
  have hδHalf := completion_grid_delta_small hg
  have hT := atlas_clock_polynomial_bound hp ha hN1 hL.le hκ.le hκ1 hδHalf
  have hS2 := data.power_cap hd hp ha hg hd₁ hd₁1 hρ hρ1 hprofile hDjet hjet num hσ hα hH hlight
  let width := narrowClassWidth (d.N k) α data.scales.depth
  have hwidth : 0 < width := narrow_class_width_pos hN0
  have hhorizon : data.scales.depth ≤ p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log (d.N k)) := by
    have hh := data.scales.own_horizon
    have hgap0 : 0 ≤ Ξ * d.L := by positivity
    linarith only [hh,hgap0]
  obtain ⟨hK,hKH⟩ := class_pinning_list_budget hN1
    (zero_le_one.trans hp.one_le_slack) hκH hαH hH1936 hhorizon
  have hflat := completion_mesh_flattening hd hp ha hσ1 hT width hwidth
  have hprec := narrow_class_precision hN1 hα.le hhorizon
  have hwidthML := class_width_lower_at_depth hN1 data.scales.class_upper hprec.2.1
  obtain ⟨_,_,_,_,hdepth,hrc0,hrcL,hprecision,_⟩ :=
    data.scales.S2_class_budgets hN hL hΞ.le hρ1 hα.le num.lam_pos.le
      num.lam_pos.le hH1936 hαH hbase
  have hGainLe := completion_gain_le_clock_gain hd₁ hρ.le hρ1 hΞ.le hL.le
  have hCmpExp := comparison_exponent_budget (mul_nonneg hΞ.le hL.le)
    hGainLe num.profile_cost num.lam_gain
  have hCmp := data.scales.comparison_clock_from_budget hp ha hN1 hL.le
    data.alpha_envelope (by simpa only [mul_assoc] using hCmpExp)
  have hrcgrid : p.r data.scales.level + data.scales.gain * d.L ∈
      Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L lam := by
    rw [data.scales.class_depth]
    exact data.scales.depth_mem
  have hsizeexp : 3 * lam ≤ εOut := by
    linarith only [num.output_cost,num.zeta_nonneg,num.lam_pos]
  have hslack : d.N k ^ α ≤ d.N k ^ εOut :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by
      linarith only [data.alpha_envelope,hsizeexp,num.lam_pos])
  have hsize : 64 * p.κ ^ 2 ≤ d.N k ^ εOut := by
    calc 64 * p.κ ^ 2 ≤ (d.N k ^ lam) * (d.N k ^ lam) ^ 2 :=
           mul_le_mul (by linarith only [hH1936])
             (pow_le_pow_left₀ (zero_le_one.trans hp.one_le_slack) hκH 2)
             (sq_nonneg _) (by positivity)
         _ = d.N k ^ (3 * lam) := by
           rw [show 3 * lam = lam * (3 : ℝ) by ring,Real.rpow_mul hN0.le]
           norm_num
           ring
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 hsizeexp
  have hroom : p.r a.level + 2 * Ξ * d.L ≤ d.L := by
    have hh := data.scales.original_depth_gap
    have hr := data.scales.room
    have hgL := mul_nonneg (hΞ.le.trans data.scales.gain_lower) hL.le
    have hXiL := mul_nonneg hΞ.le hL.le
    linarith only [hh,hr,hgL,hXiL]
  have hpoint := point_actual_width_data hd hp ha
    (fun w => (hH w).1) (fun w => (hH w).2) hd₁ hd₁1 hprofile
    (hδHalf.trans (by norm_num)) hL.le num.lam_pos num.lam_le hH1936 hHN
    data.q data.source data.mass
    (by have hh := data.scales.level_valid; omega) data.scales.atlas_before hCmp
    (hΞ.le.trans data.scales.gain_lower) hrcgrid hrc0 hrcL hdepth hwidth hwidthML hα.le
    (by simpa only [narrowClassCeiling] using hprecision)
    ⌈2 * p.κ * d.N k ^ α + p.κ⌉₊
    (by simpa only [data.scales.class_depth] using hK) hKH
    (completionMeshPower hd Mp Mf Df) (fun l _ => hflat l)
    num.t1_pos num.t1_le num.zeta_nonneg num.mesh_cost hC num.duration
    data.scales.mesh (by have hh := data.scales.mesh_pos; omega) data.scales.mesh_gain
    data.clockLarge hframeError
    (by simpa only [data.scales.class_depth,mul_assoc] using hS2)
    (by simpa only [mul_assoc] using num.profile_cost)
    (by simpa only [mul_assoc] using num.sparse_cost)
    num.epsilon_pos num.epsilon_le num.output_cost data.terminalLarge hαH hslack hsize hσ1
    hroom hT
  exact hpoint
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
