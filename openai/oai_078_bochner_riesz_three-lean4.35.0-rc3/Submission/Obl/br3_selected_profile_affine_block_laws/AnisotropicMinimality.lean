/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnisotropicMinimality.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnisotropicSaturation
import Submission.Lib.BR3DepthProfiles

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Lib.BR3DepthProfiles

/-- If the original scores are saturated and the actual angular prefix
has zero conditional rate at the earlier time, the residual aspect is at
least the supplied critical aspect. Durations and coarse binary levels
may vary with precision. -/
theorem anisotropic_residual_aspect_ge {γ β m r u e K : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hr : 0 < r) (hu : 0 < u)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m →
      ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    (ρ T Hor B A D : ℕ → ℝ) (N : ℕ → ℕ)
    (F : ∀ l, ApertureTable γ (ρ l) (T l) (Hor l) (B l) (A l))
    (hρ : ∀ l, 0 < ρ l) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hR : Tendsto (fun l => dyadicTimeDepth (ρ l) (N l)) atTop (𝓝 r))
    (hU : Tendsto (fun l => T l - dyadicTimeDepth (ρ l) (N l)) atTop (𝓝 u))
    (hE : Tendsto (fun l => A l - B l - D l) atTop (𝓝 e))
    (hshape : ∀ l, 0 ≤ B l ∧ 0 ≤ D l ∧ D l ≤ A l - B l ∧ A l + T l ≤ Hor l ∧ Hor l ≤ K)
    (hnorm : ∀ l i, ‖(F l).V i‖ ≤ 2 ∧ ‖(F l).A₀ i‖ ≤ 2)
    (hdef : Tendsto (fun l => (F l).level + β * T l - (F l).score) atTop (𝓝 0))
    (hangle : Tendsto (fun l => anisoAngularEntropy (F l) (N l) (D l) / Real.log (1 / ρ l))
      atTop (𝓝 0)) : m * u ≤ e := by
  have he : 0 ≤ e := le_of_tendsto_of_tendsto tendsto_const_nhds hE (Eventually.of_forall fun l => by
    linarith [(hshape l).2.2.1])
  have hT : Tendsto T atTop (𝓝 (r + u)) := by
    convert hR.add hU using 1 <;> funext l <;> ring
  have hTK : r + u ≤ K := le_of_tendsto hT (Eventually.of_forall fun l => by
    linarith [(hshape l).1, (hshape l).2.1, (hshape l).2.2.1, (hshape l).2.2.2.1, (hshape l).2.2.2.2])
  by_contra! hsmall
  have hratio : e / u < m := (div_lt_iff₀ hu).mpr (by linarith)
  let E := (e / u + m) / 2
  have hratioE : e / u < E := by dsimp [E]; linarith
  have hE0 : 0 ≤ E := (div_nonneg he hu.le).trans hratioE.le
  have hEm : E < m := by dsimp [E]; linarith
  obtain ⟨δ, hδ, Hδ⟩ := Hbelow E hE0 hEm
  let τ := min r u / 2
  have hτ : 0 < τ := div_pos (lt_min hr hu) (by norm_num)
  have hτr : τ < r := by dsimp [τ]; linarith [min_le_left r u]
  have hτu : τ < u := by dsimp [τ]; linarith [min_le_right r u]
  have hτK : τ ≤ K := by linarith
  let κ := δ * u / 4
  have hκ : 0 < κ := div_pos (mul_pos hδ hu) (by norm_num)
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := uniform_anisotropic_aspect_obstruction hγ hγ1 hτ hτK hκ Hbase Hδ
  have hprec := hρlim.eventually (gt_mem_nhds (lt_min hρ₀ zero_lt_one))
  have hrlow := (hR.eventually (lt_mem_nhds hτr)).mono fun l hl => hl.le
  have hulow := (hU.eventually (lt_mem_nhds hτu)).mono fun l hl => hl.le
  have hratioLim := hE.div hU hu.ne'
  have hratioSmall := (hratioLim.eventually (gt_mem_nhds hratioE)).mono fun l hl => hl.le
  have hell := log_precision_tendsto hρ hρlim
  have hcover : Tendsto (fun l => (Real.log (515 ^ 4 : ℕ) + 8 * Real.log 16) / Real.log (1 / ρ l))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hell
  have hrhs : Tendsto (fun l => (F l).level + β * T l - (F l).score + 2 * κ +
      (2 * anisoAngularEntropy (F l) (N l) (D l) + Real.log (515 ^ 4 : ℕ) + 8 * Real.log 16) /
        Real.log (1 / ρ l)) atTop (𝓝 (2 * κ)) := by
    have hc : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 (2 : ℝ)) := tendsto_const_nhds
    have ha : Tendsto (fun l => 2 * (anisoAngularEntropy (F l) (N l) (D l) / Real.log (1 / ρ l)))
        atTop (𝓝 0) := by simpa only [mul_zero] using hc.mul hangle
    have hh := (hdef.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => 2 * κ) atTop (𝓝 (2 * κ)))).add (ha.add hcover)
    convert hh using 1
    · funext l
      ring
    · ring
  have hlhs : Tendsto (fun l => δ * (T l - dyadicTimeDepth (ρ l) (N l))) atTop (𝓝 (δ * u)) :=
    tendsto_const_nhds.mul hU
  have hbound : ∀ᶠ l in atTop, δ * (T l - dyadicTimeDepth (ρ l) (N l)) ≤
      (F l).level + β * T l - (F l).score + 2 * κ +
        (2 * anisoAngularEntropy (F l) (N l) (D l) + Real.log (515 ^ 4 : ℕ) + 8 * Real.log 16) /
          Real.log (1 / ρ l) := by
    filter_upwards [hprec, hrlow, hulow, hratioSmall] with l hpl hrl hul hEl
    exact Hρ (ρ l) (hρ l) hpl (T l) (Hor l) (B l) (A l) (D l) (F l) (N l)
      (hshape l).1 (hshape l).2.1 (hshape l).2.2.1 (hshape l).2.2.2.1 (hshape l).2.2.2.2
      hrl hul hEl (hnorm l)
  have hh := le_of_tendsto_of_tendsto hlhs hrhs hbound
  dsimp only [κ] at hh
  nlinarith [mul_pos hδ hu]

end Submission.Obl.br3_selected_profile_affine_block_laws
