/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/SupportedEstimates.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0448, commit 46fd597623c5.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/SupportedEstimates.lean.
The source includes the work of x0291 and the attributed x0237 standardization adapters.
Relocated to o134 by x0483; the imports and namespace now belong to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ApertureStandardization
import Submission.Obl.br3_selected_profile_affine_block_laws.SupportCompletion

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3RateModel Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum

/-- The universal beta bound applies directly to conditional systems with
bounds only on positive rows and columns, against their raw root benchmark. -/
theorem finiteBound_uniform_supported_root {γ β K τ κ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
      ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ F : SupportedApertureData ρ t L,
      ∀ h : ℝ, RootBound ρ γ L (fun i => ∑ j, F.p i j) F.V F.A₀ h →
      apertureTableScore γ ρ F.b F.a F.c F.p ≤ h + β * t + κ := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := finiteBound_uniform_aperture_root hγ hγ1 hτ hτK hκ Hbase
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hsmall t L hτt htL hLK F h Hroot
  have hh := F.score_le_of_root_bound (B := β * t + κ)
    (fun G h HG => by simpa only [add_assoc] using Hρ ρ hρ hsmall t L hτt htL hLK G h HG)
    Hroot
  simpa only [add_assoc] using hh

/-- The actual finite root supremum is always available for a normalized
support-bounded conditional system; no bound on zero-mass coordinates is needed. -/
theorem finiteBound_uniform_supported_supremum {γ β K τ κ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
      ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ F : SupportedApertureData ρ t L,
      apertureTableScore γ ρ F.b F.a F.c F.p -
        rootSupremum ρ γ L (fun i => ∑ j, F.p i j) F.V F.A₀ ≤ β * t + κ := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := finiteBound_uniform_supported_root hγ hγ1 hτ hτK hκ Hbase
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hsmall t L hτt htL hLK F
  have Hroot := rootBound_twice_horizon (L := L) hρ (hsmall.trans_le (min_le_right _ _))
    hγ.le hγ1.le (fun i => ∑ j, F.p i j) F.V F.A₀
    (fun i => sum_nonneg (fun j _ => F.nonneg i j)) F.prob
  have hh := Hρ ρ hρ hsmall t L hτt htL hLK F _ (rootBound_rootSupremum Hroot)
  linarith only [hh]

end Submission.Obl.br3_selected_profile_affine_block_laws
