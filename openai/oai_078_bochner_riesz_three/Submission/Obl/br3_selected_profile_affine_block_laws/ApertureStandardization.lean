/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ApertureStandardization.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0448, commit 46fd597623c5.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ApertureStandardization.lean.
The source includes the work of x0291 and the attributed x0237 standardization adapters.
Relocated to o134 by x0483; the imports and namespace now belong to this obligation.
-/

-- Adapted from this LOT tree: o063, branch x0237, commit a9d671e.
-- Submission/Obl/br3_compact_positive_aspect_rate_improvement/ApertureStandardization.lean, written by session x0237.
-- Relocated into this obligation; accepted libraries are imported directly.

import Submission.Lib.BR3RootSupremum
import Submission.Obl.br3_selected_profile_affine_block_laws.VariableStandardization
import Submission.Obl.br3_finite_cap_regularization

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Submission.Lib.BR3RootSupremum
open Submission.Lib.BR3RateModel
open Submission.Lib.BR3Transport

/-- The original compact finite bounds give all variable-shape aperture
estimates at the same cap weight and duration rate. -/
theorem finiteBound_uniform_aperture {γ β K τ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    UniformApertureEstimate γ β K τ := by
  intro κ hκ
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := finiteBound_uniform_variable hγ hγ1 hκ hτ hτK Hbase
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hsmall t L hτt htL hLK F h Hcap
  have hh := Hρ ρ hρ hsmall t L hτt htL hLK F.n F.m F.p F.μ F.ν
    F.V F.A₀ F.b F.a F.c F.r F.z F.w h F.nonneg F.prob F.row F.col
    F.shape F.sep F.compat Hcap
  unfold ApertureData.score apertureTableScore
  simp_rw [← F.row, ← F.col]
  exact hh

/-- The full beta-rate estimate holds uniformly against every stochastic
root upper bound at every duration in a fixed compact positive range. -/
theorem finiteBound_uniform_aperture_root {γ β K τ κ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
    ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ F : ApertureData ρ t L,
    ∀ h : ℝ, RootBound ρ γ L F.μ F.V F.A₀ h → F.score γ ≤ h + β * t + κ :=
  uniform_aperture_root_estimate Submission.br3_finite_cap_regularization
    hγ.le hγ1.le hτ hτK hκ (finiteBound_uniform_aperture hγ hγ1 hτ hτK Hbase)

/-- Whenever the root scores are bounded above, the full uniform estimate
may subtract their actual supremum on the original particle law. -/
theorem finiteBound_uniform_aperture_rootSupremum {γ β K τ κ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
    ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ F : ApertureData ρ t L,
    (∃ h : ℝ, RootBound ρ γ L F.μ F.V F.A₀ h) →
      F.score γ - rootSupremum ρ γ L F.μ F.V F.A₀ ≤ β * t + κ := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := finiteBound_uniform_aperture_root hγ hγ1 hτ hτK hκ Hbase
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hsmall t L hτt htL hLK F hroot
  obtain ⟨h, Hroot⟩ := hroot
  have hh := Hρ ρ hρ hsmall t L hτt htL hLK F _ (rootBound_rootSupremum Hroot)
  linarith only [hh]

end Submission.Obl.br3_selected_profile_affine_block_laws
