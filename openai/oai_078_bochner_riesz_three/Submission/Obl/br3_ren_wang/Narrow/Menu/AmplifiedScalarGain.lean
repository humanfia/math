-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/AmplifiedScalarGain.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/AmplifiedScalarGain.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/AmplifiedScalarGain.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.ScalarProfileGain
import Submission.Obl.br3_ren_wang.Narrow.Menu.BallUnequalCostStability

/-!
A finite amplification of point excess pays a small loss in the actual
fine-pencil exponent, even after an ordinary outer point window.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- Amplification on an actual coarse clock, with the fine angular
loss charged on its remaining clock only. -/
theorem scalarGain_of_amplification_with_fine_deficit
    {h g : ℝ → ℝ} {s d γ K a c β θ : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hK : 0 ≤ K) (hθ : 0 < θ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c < 1)
    (hβ : 0 < β) (hβs : β ≤ s)
    (hhzero : h 0 = 0)
    (hhbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hhlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|)
    (hcoarse : ∀ t ∈ Set.Icc (0 : ℝ) c, s * t ≤ g t)
    (hfine : ∀ t ∈ Set.Icc (0 : ℝ) (1 - a - c), β * t ≤ g (c + t) - g c)
    (hamp : (4 * (K + γ / 8) / (γ / 8)) * (h a - d * a) + θ ≤
      h (a + c) - d * (a + c))
    (hbudget : (s - β) * (1 - a - c) ≤
      (γ / 8) * θ / (4 * (K + γ / 8))) : ScalarProfileGain h g s d γ := by
  let ζ := γ / 8
  let e := ζ * θ / (8 * (K + ζ))
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  have he : 0 < e := by dsimp only [e]; positivity
  have hs1 : s ≤ 1 := by linarith only [hsd, hds]
  have hA : 0 ≤ d / 2 - (s / 2 - γ) := by linarith only [hsd, hγ]
  have hB : 0 ≤ 1 - d / 2 - (s / 2 - γ) := by linarith only [hds, hγ]
  have hζA : ζ ≤ d / 2 - (s / 2 - γ) := by dsimp only [ζ]; linarith only [hsd, hγ]
  have hζB : ζ ≤ (1 - d / 2 - (s / 2 - γ)) / 2 := by
    dsimp only [ζ]; linarith only [hds, hγ]
  have hdef : 0 ≤ s - β := sub_nonneg.mpr hβs
  have heq : ζ * θ / (4 * (K + ζ)) = 2 * e := by
    dsimp only [e]; field_simp; ring
  change (s - β) * (1 - a - c) ≤ ζ * θ / (4 * (K + ζ)) at hbudget
  rw [heq] at hbudget
  refine ⟨a, c, s, β, e, ha, hc, hac, hs, hs1, hβ, hβs.trans hs1,
    he, hcoarse, hfine, ?_⟩
  intro oP oQ u v p q r z hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
  have hh := ballTubeCost_gap_of_amplification hA hB hK hζ hζA hζB ha hc hac.le
    hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz hhzero hhbase hhlip hamp
  rw [heq] at hh
  have hw : v - u ≤ 1 - a - c := by linarith only [hu, hv]
  have hloss : (s - β) * (v - u) ≤ 2 * e :=
    (mul_le_mul_of_nonneg_left hw hdef).trans hbudget
  have hdiff := ballUnequalCost_angle_difference h
    (s / 2 - γ) (s / 2 - γ) (β / 2 - γ)
    (s / 2 - γ) (s / 2 - γ) (s / 2 - γ) a c oP oQ u v p q r z
  have hequal : ballUnequalCost h (s / 2 - γ) (s / 2 - γ) (s / 2 - γ)
      a c oP oQ u v p q r z =
      ballTubeCost h (s / 2 - γ) a c oP oQ u v p q r z := rfl
  rw [hequal] at hdiff
  nlinarith only [hh, hloss, hdiff]

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
