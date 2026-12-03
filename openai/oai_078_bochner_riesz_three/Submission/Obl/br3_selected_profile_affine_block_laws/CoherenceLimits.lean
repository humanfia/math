/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CoherenceLimits.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o063, branch x0237, commit bdcfae2.
Source: Submission/Obl/br3_compact_positive_aspect_rate_improvement/CoherenceLimits.lean. Written in this workspace by x0237.
Original attributions retained below; relocated to o134 by x0483.
-/

import Mathlib

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped Topology
open Filter

/-- Uniform finite estimates with arbitrarily small fixed errors imply
vanishing mass when the limiting gain is strictly positive. -/
theorem mass_tendsto_zero_of_uniform_error {mass gain budget : ℕ → ℝ} {g : ℝ}
    (hmass : ∀ l, 0 ≤ mass l) (hg : 0 < g)
    (hgain : Tendsto gain atTop (𝓝 g)) (hbudget : Tendsto budget atTop (𝓝 0))
    (hbound : ∀ κ : ℝ, 0 < κ → ∀ᶠ l in atTop, gain l * mass l ≤ budget l + κ) :
    Tendsto mass atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    exact Eventually.of_forall (fun l => hz.trans_le (hmass l))
  · intro z hz
    have hzg : 0 < z * g := mul_pos hz hg
    have hκ : 0 < z * g / 8 := by positivity
    have hgain' := hgain.eventually (lt_mem_nhds (by linarith : g / 2 < g))
    have hbudget' := hbudget.eventually (gt_mem_nhds hκ)
    filter_upwards [hgain', hbudget', hbound (z * g / 8) hκ] with l hl hb hboundl
    apply (mul_lt_mul_iff_right₀ hg).mp
    have hh := mul_le_mul_of_nonneg_right hl.le (hmass l)
    nlinarith only [hh, hb, hboundl, hzg]

/-- Any fixed multiplicative loss in width is absorbed by an arbitrary
positive slack in depth as the physical precision tends to zero. -/
theorem eventually_rpow_constant_absorbed {ρ : ℕ → ℝ} {ν : ℝ} (hν : 0 < ν)
    (hρlim : Tendsto ρ atTop (𝓝 0)) (C : ℝ) :
    ∀ᶠ l in atTop, C * (ρ l) ^ ν ≤ 1 := by
  have hpow : Tendsto (fun l => (ρ l) ^ ν) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hν.ne', Function.comp_def] using
      ((Real.continuous_rpow_const hν.le).tendsto 0).comp hρlim
  have hm : Tendsto (fun l => C * (ρ l) ^ ν) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul C
  exact (hm.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).mono (fun _ h => h.le)

end Submission.Obl.br3_selected_profile_affine_block_laws
