-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/ReflectedScalarGain.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/ReflectedScalarGain.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/ReflectedScalarGain.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.ReflectedProfileCost
import Submission.Obl.br3_ren_wang.Narrow.Menu.ScalarProfileGain

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- A reflected point excess pays a nearly conserved angular deficit.
The coarse and fine exponents are independently certified. -/
theorem scalarGain_of_reflected_excess
    {h g : ℝ → ℝ} {s d γ K ζ c α β θ : ℝ}
    (hK : 0 ≤ K) (hζ : 0 < ζ) (hθ : 0 < θ)
    (hc : 0 < c) (hc1 : c < 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hAC : 0 ≤ d / 2 - (α / 2 - γ))
    (hBC : 0 ≤ 1 - d / 2 - (α / 2 - γ))
    (hAF : 0 ≤ d / 2 - (β / 2 - γ))
    (hBF : 0 ≤ 1 - d / 2 - (β / 2 - γ))
    (hζBF : ζ ≤ 1 - d / 2 - (β / 2 - γ))
    (hζAC : ζ ≤ (d / 2 - (α / 2 - γ)) / 2)
    (hhzero : h 0 = 0)
    (hhbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hhlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|)
    (hcoarse : ∀ t ∈ Set.Icc (0 : ℝ) c, α * t ≤ g t)
    (hfine : ∀ t ∈ Set.Icc (0 : ℝ) (1 - c), β * t ≤ g (c + t) - g c)
    (hexcess : d * (1 - c) + θ ≤ h (1 - c))
    (hbudget : s - (α * c + β * (1 - c)) ≤ ζ * θ / (4 * (K + ζ))) :
    ScalarProfileGain h g s d γ := by
  let e := ζ * θ / (8 * (K + ζ))
  have he : 0 < e := by dsimp only [e]; positivity
  refine ⟨0, c, α, β, e, le_rfl, hc.le, by simpa only [zero_add] using hc1,
    hα, hα1, hβ, hβ1, he, hcoarse, ?_, ?_⟩
  · simpa only [sub_zero] using hfine
  · intro oP oQ u v p q r z hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
    have hoQ0 : oQ = 0 := by linarith only [hoP, hoPQ, hoQ]
    have hoP0 : oP = 0 := by linarith only [hoP, hoPQ, hoQ]
    have hr0 : 0 ≤ r := (hu.trans huv).trans hvr
    have hr1 : r ≤ 1 := by linarith only [hrz, hz, hv]
    have hh := terminalNestedCost_gap_reflected hAC hBC hAF hBF hK hζ hζBF hζAC
      (L := 1) ⟨hc.le, hc1.le⟩ hu huv (by simpa only [sub_zero] using hv)
      hup hpq hq hvr hrz hz hhbase hexcess
      (hhlip (1 - c) ⟨by linarith only [hc1], by linarith only [hc]⟩ r ⟨hr0, hr1⟩)
    have hcost : (d + s) / 2 - γ + e ≤
        terminalNestedCost h (α / 2 - γ) (β / 2 - γ) 1 c u v p q r z := by
      have hd : ζ * θ / (4 * (K + ζ)) = 2 * e := by dsimp only [e]; field_simp; ring
      rw [hd] at hh hbudget
      nlinarith only [hh, hbudget]
    rw [hoP0, hoQ0]
    simpa only [ballUnequalCost, windowCost, hhzero, zero_add, sub_zero, sub_self,
      mul_zero, zero_mul, zero_div, add_zero] using hcost

/-- A positive root pencil improvement on a terminal point clock pays
its outer point loss linearly. The coarse tube cut is exactly zero. -/
theorem scalarGain_of_terminal_pencil_improvement
    {h g : ℝ → ℝ} {s d γ L β : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hL : 0 < L) (hL1 : L ≤ 1) (hsβ : s < β) (hβ1 : β ≤ 1) (hβs : β ≤ s + γ)
    (hhzero : h 0 = 0)
    (hhbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hgzero : g 0 = 0)
    (hprefix : ∀ t ∈ Set.Icc (0 : ℝ) L, β * t ≤ g t)
    (hpoint : h (1 - L) - d * (1 - L) ≤ (β - s) * L / 4) :
    ScalarProfileGain h g s d γ := by
  let Δ := (β - s) * L
  have hΔ : 0 < Δ := mul_pos (sub_pos.mpr hsβ) hL
  have hs1 : s ≤ 1 := by linarith only [hsd, hds]
  refine ⟨1 - L, 0, s, β, Δ / 4, sub_nonneg.mpr hL1, le_rfl, by linarith only [hL],
    hs, hs1, hs.trans hsβ, hβ1, by positivity, ?_, ?_, ?_⟩
  · intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    simp only [ht0, mul_zero, hgzero, le_refl]
  · intro t ht
    have hh := hprefix t ⟨ht.1, by linarith only [ht.2]⟩
    simpa only [zero_add, hgzero, sub_zero] using hh
  · intro oP oQ u v p q r z hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
    have hbudget : s * (1 - (1 - L)) + Δ ≤
        s * 0 + β * (1 - (1 - L) - 0) := by dsimp only [Δ]; ring_nf; exact le_rfl
    have hh := ballUnequalCost_gap_of_angular_bonus hγ hsd hds hβs
      (sub_nonneg.mpr hL1) (c := 0) le_rfl (by linarith only [hL])
      hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz hhzero hhbase hbudget hpoint
    exact hh

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
