/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/FixedStandardization.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0448, commit 46fd597623c5.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FixedStandardization.lean.
The source includes the work of x0291 and the attributed x0237 standardization adapters.
Relocated to o134 by x0483; the imports and namespace now belong to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ApertureBound

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3RateModel Submission.Lib.BR3Transport

/-- The inherited fixed-shape estimate in the array interface used by the
variable-shape standardization. -/
theorem finiteBound_uniform_fixed {γ β κ K τ : ℝ}
    (hκ : 0 < κ) (hτ : 0 < τ) (hτK : τ ≤ K)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 →
      ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K →
      ∀ B A : ℝ, 0 ≤ B → B ≤ A → A + t ≤ L →
      ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ)
        (V A₀ : Fin n → ℂ) (c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ),
      (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 →
      (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) →
      (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) →
      (∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|) →
      (∀ i j, 0 < p i j →
        InRectangle (V i) (z j) (r j) (e ^ B) (e ^ A) ∧
        InRectangle (A₀ i + c j • V i) (w j) (r j) (e ^ (B + t)) (e ^ (A + t))) →
      CapMassBound e γ L μ V A₀ h →
      (1 + γ) * B + (1 - γ) * A - logTransport p μ ν c / Real.log (1 / e) ≤
        h + β * t + κ := by
  obtain ⟨e₀, he₀, H₀⟩ := aperture_bound_of_finiteBound hκ hτ hτK
    (Hbase (K / τ) (div_nonneg (hτ.trans_le hτK).le hτ.le))
  refine ⟨e₀, he₀, ?_⟩
  intro e he hesmall t L hτt htL hLK B A hB hBA hAL n m p μ ν V A₀ c r z w h
    hp hprob hrow hcol htime hsep hcompat hcap
  exact H₀ e he hesmall t L B A hτt htL hLK hB hBA hAL
    ⟨n, m, p, μ, ν, V, A₀, c, r, z, w, h, hp, hprob, hrow, hcol,
      htime, hsep, hcompat, hcap⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
