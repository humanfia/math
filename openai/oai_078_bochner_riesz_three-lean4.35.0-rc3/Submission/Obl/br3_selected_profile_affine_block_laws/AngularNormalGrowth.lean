/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/AngularNormalGrowth.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnisotropicSaturation
import Submission.Lib.BR3DepthProfiles.PrecisionDiagonal

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3RateModel

/-- The aspect-zero improvement forces a quantitative amount of normal
uncertainty at every earlier positive clock. This is on the original
saturated laws, with no angular entropy limit or homogeneity assumed. -/
theorem normal_increment_eventually_ge {γ β δ r u K : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hr : 0 < r) (hu : 0 < u)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hbetter : FiniteBound γ (β - δ) 0)
    (ρ T Hor B A : ℕ → ℝ) (N : ℕ → ℕ)
    (F : ∀ l, ApertureTable γ (ρ l) (T l) (Hor l) (B l) (A l))
    (hρ : ∀ l, 0 < ρ l) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hR : Tendsto (fun l => dyadicTimeDepth (ρ l) (N l)) atTop (𝓝 r))
    (hU : Tendsto (fun l => T l - dyadicTimeDepth (ρ l) (N l)) atTop (𝓝 u))
    (hshape : ∀ l, 0 ≤ B l ∧ B l ≤ A l ∧ A l + T l ≤ Hor l ∧ Hor l ≤ K)
    (hnorm : ∀ l i, ‖(F l).V i‖ ≤ 2 ∧ ‖(F l).A₀ i‖ ≤ 2)
    (hdef : Tendsto (fun l => (F l).level + β * T l - (F l).score) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop,
      δ * u / 2 - ε ≤
        anisoAngularEntropy (F l) (N l) (A l - B l) / Real.log (1 / ρ l) := by
  have hT : Tendsto T atTop (𝓝 (r + u)) := by
    convert hR.add hU using 1 <;> funext l <;> ring
  have hTK : r + u ≤ K := le_of_tendsto hT (Eventually.of_forall fun l => by
    linarith only [(hshape l).1, (hshape l).2.1, (hshape l).2.2.1, (hshape l).2.2.2])
  let τ := min r u / 2
  have hτ : 0 < τ := div_pos (lt_min hr hu) (by norm_num)
  have hτr : τ < r := by dsimp only [τ]; linarith only [min_le_left r u, hr]
  have hτu : τ < u := by dsimp only [τ]; linarith only [min_le_right r u, hu]
  have hτK : τ ≤ K := by linarith only [hτr, hu, hTK]
  have hrlow := (hR.eventually (lt_mem_nhds hτr)).mono fun l hl => hl.le
  have hulow := (hU.eventually (lt_mem_nhds hτu)).mono fun l hl => hl.le
  have hcover : Tendsto
      (fun l => (Real.log (515 ^ 4 : ℕ) + 8 * Real.log 16) / Real.log (1 / ρ l))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim)
  intro ε hε
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := uniform_anisotropic_aspect_obstruction
    hγ hγ1 hτ hτK (show 0 < ε / 4 by positivity) Hbase Hbetter
  have hprec := hρlim.eventually (gt_mem_nhds (lt_min hρ₀ zero_lt_one))
  have hsmall := hdef.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))
  have hcoverSmall := hcover.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))
  have hleft := (hU.const_mul δ).eventually
    (lt_mem_nhds (show δ * u - ε / 4 < δ * u by linarith only [hε]))
  filter_upwards [hprec, hrlow, hulow, hsmall, hcoverSmall, hleft] with l hpl hrl hul hdl hcl hll
  have hh := Hρ (ρ l) (hρ l) hpl (T l) (Hor l) (B l) (A l) (A l - B l) (F l) (N l)
    (hshape l).1 (sub_nonneg.mpr (hshape l).2.1) le_rfl
    (hshape l).2.2.1 (hshape l).2.2.2 hrl hul (by simp) (hnorm l)
  have hh' : δ * (T l - dyadicTimeDepth (ρ l) (N l)) ≤
      (F l).level + β * T l - (F l).score + 2 * (ε / 4) +
      2 * (anisoAngularEntropy (F l) (N l) (A l - B l) / Real.log (1 / ρ l)) +
      (Real.log (515 ^ 4 : ℕ) + 8 * Real.log 16) / Real.log (1 / ρ l) := by
    convert hh using 1 <;> ring
  linarith only [hh', hdl, hcl, hll, hε]

/-- Any limiting normal entropy on these same laws satisfies the same
strict growth bound. -/
theorem normal_increment_ge_of_limits {γ β δ r u K v : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hr : 0 < r) (hu : 0 < u)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hbetter : FiniteBound γ (β - δ) 0)
    (ρ T Hor B A : ℕ → ℝ) (N : ℕ → ℕ)
    (F : ∀ l, ApertureTable γ (ρ l) (T l) (Hor l) (B l) (A l))
    (hρ : ∀ l, 0 < ρ l) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hR : Tendsto (fun l => dyadicTimeDepth (ρ l) (N l)) atTop (𝓝 r))
    (hU : Tendsto (fun l => T l - dyadicTimeDepth (ρ l) (N l)) atTop (𝓝 u))
    (hshape : ∀ l, 0 ≤ B l ∧ B l ≤ A l ∧ A l + T l ≤ Hor l ∧ Hor l ≤ K)
    (hnorm : ∀ l i, ‖(F l).V i‖ ≤ 2 ∧ ‖(F l).A₀ i‖ ≤ 2)
    (hdef : Tendsto (fun l => (F l).level + β * T l - (F l).score) atTop (𝓝 0))
    (hangle : Tendsto (fun l => anisoAngularEntropy (F l) (N l) (A l - B l) /
      Real.log (1 / ρ l)) atTop (𝓝 v)) : δ * u / 2 ≤ v := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hh : δ * u / 2 - ε ≤ v := le_of_tendsto_of_tendsto tendsto_const_nhds hangle
    (normal_increment_eventually_ge hγ hγ1 hr hu Hbase Hbetter ρ T Hor B A N F
      hρ hρlim hR hU hshape hnorm hdef ε hε)
  linarith only [hh]

end Submission.Obl.br3_selected_profile_affine_block_laws
