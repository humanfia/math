/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CoherenceLimit.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CoherenceMass
import Submission.Lib.BR3DepthProfiles.PrecisionDiagonal

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology MeasureTheory
open Submission.Lib.BR3RateModel
open Submission.Lib.BR3RootSupremum
open Submission.Lib.BR3Transport (fiberMass)

/-- A positive limiting coefficient and arbitrarily small additive
budgets force a nonnegative failure probability to vanish. -/
theorem failure_mass_tendsto_zero {p coefficient budget : ℕ → ℝ} {c : ℝ}
    (hp : ∀ n, 0 ≤ p n) (hc : 0 < c)
    (hcoefficient : Tendsto coefficient atTop (𝓝 c))
    (hbudget : Tendsto budget atTop (𝓝 0))
    (hbound : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, coefficient n * p n ≤ budget n + η) :
    Tendsto p atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcoef := hcoefficient.eventually (lt_mem_nhds (show c / 2 < c by linarith))
  have hbud := hbudget.eventually (gt_mem_nhds (show 0 < ε * c / 8 by positivity))
  have hb := hbound (ε * c / 8) (by positivity)
  filter_upwards [hcoef, hbud, hb] with n hn hbn hboundn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hp n)]
  have hlow : c / 2 * p n ≤ coefficient n * p n :=
    mul_le_mul_of_nonneg_right hn.le (hp n)
  nlinarith

namespace PhysicalCoherencePair

/-- Coherence in probability on precision-dependent actual laws.
All common/intersection and original-aperture estimates come from Hbase;
the sole dependence input is the domination bound after the actual band
restriction. -/
theorem angle_event_tendsto_zero
    {Ω : ℕ → Type} [∀ l, Fintype (Ω l)] [∀ l, MeasurableSpace (Ω l)]
    [∀ l, MeasurableSingletonClass (Ω l)]
    {γ β K τ E ξ e₀ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K)
    (hξ : 0 < ξ) (hwidth : E + ξ < e₀)
    (hgain : 0 < 2 * γ * (e₀ - E) - (1 + γ) * ξ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (ρ B Asp T Hor error : ℕ → ℝ)
    (F : ∀ l, PhysicalCoherencePair γ (ρ l) (B l) (Asp l) (T l) (Hor l) (Ω l))
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hasp : Tendsto Asp atTop (𝓝 e₀))
    (htime : ∀ l, τ ≤ T l ∧ T l ≤ Hor l ∧ Hor l ≤ K)
    (hleft : Tendsto (fun l => (F l).level + β * T l - (F l).leftScore) atTop (𝓝 0))
    (hright : Tendsto (fun l => (F l).level + β * T l - (F l).rightScore) atTop (𝓝 0))
    (herror : Tendsto (fun l => error l / Real.log (1 / ρ l)) atTop (𝓝 0))
    (hdep : ∀ (l : ℕ) (j : Fin (⌊E / ξ⌋₊ + 1))
      (hj : 0 < fiberMass (F l).pair.p ((F l).angleTag E ξ) (some j)),
      ((F l).condition ((F l).angleTag E ξ) (some j) (hρ l) (hρ1 l) hj).dependence ≤
        error l + Real.log (1 / fiberMass (F l).pair.p ((F l).angleTag E ξ) (some j))) :
    Tendsto (fun l => ∑ ω, if (ρ l) ^ E ≤ (F l).angleSine ω then (F l).pair.p ω else 0)
      atTop (𝓝 0) := by
  have hell := Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim
  let cover := Real.log (11 ^ 4 : ℕ) + 2 * Real.log (242 * 101 ^ 4 : ℕ)
  let cardCost := 9 * Real.log (Fintype.card (AngleBandAlphabet E ξ))
  let coefficient := fun l => 2 * γ * (Asp l - E) -
    ((1 + γ) * ξ + (cover + error l) / Real.log (1 / ρ l))
  let budget := fun l => ((F l).level + β * T l - (F l).leftScore) +
    ((F l).level + β * T l - (F l).rightScore) + cardCost / Real.log (1 / ρ l)
  have hcover : Tendsto (fun l => cover / Real.log (1 / ρ l)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hell
  have hcard : Tendsto (fun l => cardCost / Real.log (1 / ρ l)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hell
  have hcoef : Tendsto coefficient atTop (𝓝 (2 * γ * (e₀ - E) - (1 + γ) * ξ)) := by
    have hdiv : Tendsto (fun l => (cover + error l) / Real.log (1 / ρ l)) atTop (𝓝 0) := by
      simpa only [add_div, zero_add] using hcover.add herror
    simpa only [add_zero] using
      (tendsto_const_nhds.mul (hasp.sub tendsto_const_nhds)).sub
        (tendsto_const_nhds.add hdiv)
  have hbud : Tendsto budget atTop (𝓝 0) := by
    simpa only [add_zero] using (hleft.add hright).add hcard
  apply failure_mass_tendsto_zero
    (fun l => sum_nonneg (fun ω _ => by split_ifs <;> simp [(F l).pair.nonneg ω])) hgain hcoef hbud
  intro η hη
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := finiteBound_uniform_aperture hγ hγ1 hτ hτK Hbase (η / 2) (by positivity)
  have hprecision := hρlim.eventually (gt_mem_nhds (lt_min hρ₀ zero_lt_one))
  have hshape := (hasp.eventually (lt_mem_nhds hwidth)).mono fun l hl => hl.le
  filter_upwards [hprecision, hshape] with l hl hs
  have Hbound := Hρ (ρ l) (hρ l) hl (T l) (Hor l) (htime l).1 (htime l).2.1 (htime l).2.2
  have hh := (F l).angle_event_mass_bound (hρ l) (hρ1 l) hγ.le hξ (by linarith) hs Hbound (hdep l)
  change coefficient l * _ ≤ _ + 2 * (η / 2) + _ at hh
  change coefficient l * _ ≤ budget l + η
  dsimp only [budget, cardCost]
  linarith only [hh]

end PhysicalCoherencePair

end Submission.Obl.br3_selected_profile_affine_block_laws
