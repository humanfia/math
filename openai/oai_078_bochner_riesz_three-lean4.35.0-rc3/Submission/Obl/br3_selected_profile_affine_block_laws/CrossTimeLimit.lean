/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CrossTimeLimit.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o063, branch x0237, commit bdcfae2.
Source: Submission/Obl/br3_compact_positive_aspect_rate_improvement/CrossTimeLimit.lean. Written in this workspace by x0237.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CrossTimeCoherence
import Submission.Obl.br3_selected_profile_affine_block_laws.CoherenceLimits
import Submission.Lib.BR3DepthProfiles.PrecisionDiagonal

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped Classical Topology
open Finset Filter MeasureTheory

/-- The conversion cost has the expected scalar limit on the same
sequence as the actual shape and clock limits. -/
theorem cross_time_conversionLoss_tendsto
    {ρ r t L br er bt et : ℕ → ℝ} {r₀ t₀ br₀ er₀ bt₀ et₀ : ℝ}
    (S : ∀ l, CrossTimeAperturePair (ρ l) (r l) (t l) (L l) (br l) (er l) (bt l) (et l))
    (hρ : ∀ l, 0 < ρ l) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 r₀)) (ht : Tendsto t atTop (𝓝 t₀))
    (hbr : Tendsto br atTop (𝓝 br₀)) (her : Tendsto er atTop (𝓝 er₀))
    (hbt : Tendsto bt atTop (𝓝 bt₀)) (het : Tendsto et atTop (𝓝 et₀)) :
    Tendsto (fun l => (S l).conversionLoss) atTop
      (𝓝 (6 * (|br₀ - bt₀| + |br₀ + er₀ - (bt₀ + et₀)|) + 2 * (t₀ - r₀))) := by
  have hlog := Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim
  have hd := ((hbr.sub hbt).abs.add ((hbr.add her).sub (hbt.add het)).abs).const_mul 6
  have hh := (hd.add ((ht.sub hr).const_mul 2)).add
    (hlog.const_div_atTop (4 * Real.log 265 + 2 * Real.log 4))
  simpa only [add_zero, CrossTimeAperturePair.conversionLoss] using hh

/-- The bandwise conversion cost is retained in the limiting gain,
while the ORIGINAL saturation deficits tend to zero. Thus any strictly
positive limiting gain gives actual cross-time coherence in probability. -/
theorem cross_time_converted_angle_mass_tendsto_zero
    {γ β K τ E ξ e c : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β)
    (hτ : 0 < τ) (hτK : τ ≤ K)
    (Hbase : ∀ A : ℝ, 0 ≤ A → Submission.Lib.BR3RateModel.FiniteBound γ β A)
    {ρ r t L br er bt et : ℕ → ℝ}
    (S : ∀ l, CrossTimeAperturePair (ρ l) (r l) (t l) (L l) (br l) (er l) (bt l) (et l))
    (hρ : ∀ l, 0 < ρ l) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hshape : ∀ l, τ ≤ r l ∧ r l ≤ t l ∧ t l ≤ L l ∧ L l ≤ K)
    (hfine : ∀ l j, (S l).finePhysical j ∈ Set.Icc (0 : ℝ) 1)
    (hE : 0 ≤ E) (hξ : 0 < ξ) (hdepth : E + ξ < e)
    (her : Tendsto er atTop (𝓝 e))
    (hconversion : Tendsto (fun l => (S l).conversionLoss) atTop (𝓝 c))
    (hgap : c + (1 + γ) * ξ < 2 * γ * (e - E))
    (hdeficit : Tendsto (fun l => (S l).leftDeficit γ β + (S l).rightDeficit γ β) atTop (𝓝 0))
    (dep : ℕ → ℝ) (hdep : ∀ l, (S l).angleConditionalDependence (hρ l) E ξ (dep l))
    (hdepzero : Tendsto (fun l => dep l / Real.log (1 / ρ l)) atTop (𝓝 0)) :
    Tendsto (fun l => ∑ ω, if (ρ l) ^ E ≤ ((S l).convertedPair (hρ l)).sine ω then (S l).p ω else 0)
      atTop (𝓝 0) := by
  let cover := Real.log 64 + 2 * Real.log (3543122 * 256 ^ 4 : ℕ)
  let count := Fintype.card (Option (Fin (⌊E / ξ⌋₊ + 1)))
  let mass (l : ℕ) := ∑ ω, if (ρ l) ^ E ≤ ((S l).convertedPair (hρ l)).sine ω then (S l).p ω else 0
  let coefficient (l : ℕ) := 2 * γ * (er l - E) - (S l).conversionLoss - (1 + γ) * ξ -
    (cover / Real.log (1 / ρ l) + dep l / Real.log (1 / ρ l))
  let budget (l : ℕ) := (S l).leftDeficit γ β + (S l).rightDeficit γ β +
    7 * Real.log count / Real.log (1 / ρ l)
  have hlog := Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim
  have hcoefficient : Tendsto coefficient atTop (𝓝 (2 * γ * (e - E) - c - (1 + γ) * ξ)) := by
    have hh := ((((her.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => E) atTop (𝓝 E))).const_mul (2 * γ)).sub hconversion).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 + γ) * ξ) atTop (𝓝 ((1 + γ) * ξ)))).sub
        ((hlog.const_div_atTop cover).add hdepzero)
    simpa only [add_zero, sub_zero] using hh
  have hbudget : Tendsto budget atTop (𝓝 0) := by
    simpa only [add_zero] using hdeficit.add (hlog.const_div_atTop (7 * Real.log count))
  have hnonneg (l : ℕ) : 0 ≤ mass l := by
    apply sum_nonneg
    intro ω _
    split_ifs
    · exact (S l).nonneg ω
    · exact le_rfl
  have hbound (κ : ℝ) (hκ : 0 < κ) : ∀ᶠ l in atTop, coefficient l * mass l ≤ budget l + κ := by
    have hκhalf : 0 < κ / 2 := half_pos hκ
    obtain ⟨ρ₀, hρ₀, Hρ⟩ := finiteBound_uniform_cross_time_angle_mass hγ hγ1 hβ hτ hτK hκhalf Hbase
    have hsmall := hρlim.eventually (gt_mem_nhds (lt_min hρ₀ (show (0 : ℝ) < 1 by norm_num)))
    have hdepth' := her.eventually (lt_mem_nhds hdepth)
    filter_upwards [hsmall, hdepth'] with l hl hd
    have hh := Hρ (ρ l) (hρ l) hl (r l) (t l) (L l) (hshape l).1 (hshape l).2.1
      (hshape l).2.2.1 (hshape l).2.2.2 (br l) (er l) (bt l) (et l) (S l) (hfine l)
      E ξ hE hξ hd.le (dep l) (hdep l)
    dsimp only [coefficient, mass, budget, cover, count]
    convert hh using 1 <;> ring
  exact mass_tendsto_zero_of_uniform_error hnonneg (by linarith only [hgap]) hcoefficient hbudget hbound

/-- The original recorded frames inherit a converted coherence limit.
The target-frame rounding is absorbed by any positive depth slack. -/
theorem cross_time_original_angle_mass_tendsto_zero
    {ρ r t L br er bt et : ℕ → ℝ} {E ν e : ℝ}
    (S : ∀ l, CrossTimeAperturePair (ρ l) (r l) (t l) (L l) (br l) (er l) (bt l) (et l))
    (hρ : ∀ l, 0 < ρ l) (hρlim : Tendsto ρ atTop (𝓝 0)) (hν : 0 < ν)
    (her : Tendsto er atTop (𝓝 e)) (hdepth : E + ν < e)
    (hconverted : Tendsto (fun l => ∑ ω,
      if (ρ l) ^ (E + ν) ≤ ((S l).convertedPair (hρ l)).sine ω then (S l).p ω else 0) atTop (𝓝 0)) :
    Tendsto (fun l => ∑ ω, if (ρ l) ^ E ≤ (S l).originalSine ω then (S l).p ω else 0) atTop (𝓝 0) := by
  have hsmall := eventually_rpow_constant_absorbed hν hρlim 33
  have hρ1 := hρlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hdepth' := her.eventually (lt_mem_nhds hdepth)
  have hbound : ∀ᶠ l in atTop,
      (∑ ω, if (ρ l) ^ E ≤ (S l).originalSine ω then (S l).p ω else 0) ≤
        ∑ ω, if (ρ l) ^ (E + ν) ≤ ((S l).convertedPair (hρ l)).sine ω then (S l).p ω else 0 := by
    filter_upwards [hsmall, hρ1, hdepth'] with l hs h1 hd
    apply (S l).original_angle_event_mass_le_converted (hρ l)
    have hp : (ρ l) ^ (er l) ≤ (ρ l) ^ (E + ν) :=
      Real.rpow_le_rpow_of_exponent_ge (hρ l) h1.le hd.le
    have hh := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (hρ l).le E)
    rw [Real.rpow_add (hρ l)] at hp ⊢
    nlinarith only [hp, hh]
  have hnonneg : ∀ᶠ l in atTop, 0 ≤ ∑ ω, if (ρ l) ^ E ≤ (S l).originalSine ω then (S l).p ω else 0 := by
    apply Eventually.of_forall
    intro l
    apply sum_nonneg
    intro ω _
    split_ifs
    · exact (S l).nonneg ω
    · exact le_rfl
  exact squeeze_zero' hnonneg hbound hconverted

end Submission.Obl.br3_selected_profile_affine_block_laws
