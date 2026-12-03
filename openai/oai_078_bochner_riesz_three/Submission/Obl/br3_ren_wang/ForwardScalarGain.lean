import Submission.Obl.br3_ren_wang.ScalarProfileGain

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ProfileFunctional

/-- A forward point excess pays the deficit of a genuine fine pencil,
while the coarse pencil retains the original dimension s. -/
theorem scalarGain_of_forward_excess_at_original_coarse
    {h g : ℝ → ℝ} {s d γ K c β θ : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hK : 0 ≤ K) (hθ : 0 < θ) (hc : 0 < c) (hc1 : c < 1)
    (hβ : 0 < β) (hβs : β ≤ s)
    (hhzero : h 0 = 0)
    (hhbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hhlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|)
    (hcoarse : ∀ t ∈ Set.Icc (0 : ℝ) c, s * t ≤ g t)
    (hfine : ∀ t ∈ Set.Icc (0 : ℝ) (1 - c), β * t ≤ g (c + t) - g c)
    (hexcess : d * c + θ ≤ h c)
    (hbudget : s - (s * c + β * (1 - c)) ≤
      (γ / 8) * θ / (4 * (K + γ / 8))) : ScalarProfileGain h g s d γ := by
  let ζ := γ / 8
  let e := ζ * θ / (8 * (K + ζ))
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  have he : 0 < e := by dsimp only [e]; positivity
  have hs1 : s ≤ 1 := by linarith only [hsd, hds]
  have hAC : 0 ≤ d / 2 - (s / 2 - γ) := by linarith only [hsd, hγ]
  have hBC : 0 ≤ 1 - d / 2 - (s / 2 - γ) := by linarith only [hds, hγ]
  have hAF : 0 ≤ d / 2 - (β / 2 - γ) := by linarith only [hβs, hsd, hγ]
  have hBF : 0 ≤ 1 - d / 2 - (β / 2 - γ) := by linarith only [hβs, hds, hγ]
  have hζAF : ζ ≤ d / 2 - (β / 2 - γ) := by dsimp only [ζ]; linarith only [hβs, hsd, hγ]
  have hζBC : ζ ≤ (1 - d / 2 - (s / 2 - γ)) / 2 := by dsimp only [ζ]; linarith only [hds, hγ]
  refine ⟨0, c, s, β, e, le_rfl, hc.le, by simpa only [zero_add] using hc1,
    hs, hs1, hβ, hβs.trans hs1, he, hcoarse, ?_, ?_⟩
  · simpa only [sub_zero] using hfine
  · intro oP oQ u v p q r z hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
    have hoQ0 : oQ = 0 := by linarith only [hoP, hoPQ, hoQ]
    have hoP0 : oP = 0 := by linarith only [hoP, hoPQ, hoQ]
    have hq0 : 0 ≤ q := (hu.trans hup).trans hpq
    have hq1 : q ≤ 1 := by linarith only [hq, huv, hv]
    have hh := terminalNestedCost_gap hAC hBC hAF hBF hK hζ hζAF hζBC
      (L := 1) ⟨hc.le, hc1.le⟩ hu huv (by simpa only [sub_zero] using hv)
      hup hpq hq hvr hrz hz hhbase hexcess (hhlip c ⟨hc.le, hc1.le⟩ q ⟨hq0, hq1⟩)
    have hcost : (d + s) / 2 - γ + e ≤
        terminalNestedCost h (s / 2 - γ) (β / 2 - γ) 1 c u v p q r z := by
      have hd : ζ * θ / (4 * (K + ζ)) = 2 * e := by dsimp only [e]; field_simp; ring
      change s - (s * c + β * (1 - c)) ≤ ζ * θ / (4 * (K + ζ)) at hbudget
      rw [hd] at hh hbudget
      nlinarith only [hh, hbudget]
    rw [hoP0, hoQ0]
    simpa only [ballUnequalCost, windowCost, hhzero, zero_add, sub_zero, sub_self,
      mul_zero, zero_mul, zero_div, add_zero] using hcost

end Submission.Obl.br3_ren_wang.ProfileFunctional
