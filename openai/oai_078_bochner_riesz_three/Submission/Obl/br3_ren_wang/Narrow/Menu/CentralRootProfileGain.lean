-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/CentralRootProfileGain.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/CentralRootProfileGain.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/CentralRootProfileGain.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.ReflectedScalarGain
import Submission.Obl.br3_ren_wang.Narrow.Menu.SmallAngularBudgetSelection

/-!
A strict pencil profile whose best root slope exceeds s gives a scalar
gain whenever that root slope remains in the central cut-price range.
A small reflected point excess allows an ordinary improved terminal
pencil; a larger excess pays a reflected nested-profile gap instead.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

open Submission.Obl.br3_ren_wang.Narrow.Menu.AngularBudgetSelection

/-- The central positive root-slope case of the remaining profile game.
The gain is pointwise; no uniform finite-scale tolerance is asserted. -/
theorem scalarGain_of_strict_pencil_central_root
    {h g : ℝ → ℝ} {s d γ K : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hK : 0 ≤ K) (hhzero : h 0 = 0)
    (hhbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hhlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|)
    (hgzero : g 0 = 0) (hgcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hgbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, s * t ≤ g t)
    (hgupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ t)
    (hgstrict : ∀ t ∈ Set.Ioo (0 : ℝ) 1, s * t < g t)
    (hsA : s < sSup (rootSlopes g))
    (hAcap : sSup (rootSlopes g) ≤ min d (2 - d) + γ) :
    ScalarProfileGain h g s d γ := by
  let A := sSup (rootSlopes g)
  let B := min ((A - s) / 4) (γ / 4)
  let β₀ := s + B
  let ζ := γ / 8
  let q := B / 4
  let ε := ζ * q / (4 * (K + ζ))
  have hAs : s < A := hsA
  have hB : 0 < B := lt_min (by dsimp only [A]; linarith only [hsA]) (by positivity)
  have hBA : B ≤ (A - s) / 4 := min_le_left _ _
  have hBγ : B ≤ γ / 4 := min_le_right _ _
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  have hq : 0 < q := by dsimp only [q]; positivity
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hslope : s ∈ rootSlopes g := ⟨1, zero_lt_one, le_rfl, hgbase⟩
  have hA1 : A ≤ 1 := csSup_le ⟨s, hslope⟩ (fun _ ha => rootSlope_le_one hgupper ha)
  have hsβ₀ : s < β₀ := by dsimp only [β₀]; linarith only [hB]
  have hβ₀1 : β₀ ≤ 1 := by dsimp only [β₀]; linarith only [hBA, hAs, hA1]
  have hβ₀s : β₀ ≤ s + γ := by dsimp only [β₀]; linarith only [hBγ, hγ]
  obtain ⟨c, α, β, hc, hc1, _hcsmall, hsα, hα1, hαnear, hαA,
      _hβlower, hβ, hβs, hcoarse, hfine, hbudget⟩ :=
    exists_small_split_near_root (r₀ := 1 / 2) (δ := (A - s) / 2)
      hs hε (by linarith only [hAs]) (by norm_num) hgzero hgcont hgbase hgupper hgstrict
  have hβ₀α : β₀ ≤ α := by
    change A - (A - s) / 2 < α at hαnear
    dsimp only [β₀]
    linarith only [hBA, hαnear, hAs]
  have hprefix : ∀ t ∈ Set.Icc (0 : ℝ) c, β₀ * t ≤ g t := by
    intro t ht
    exact (mul_le_mul_of_nonneg_right hβ₀α ht.1).trans (hcoarse t ht)
  by_cases hpoint : h (1 - c) - d * (1 - c) ≤ q * c
  · apply scalarGain_of_terminal_pencil_improvement hs hγ hsd hds hc hc1.le
      hsβ₀ hβ₀1 hβ₀s hhzero hhbase hgzero hprefix
    dsimp only [q, β₀] at *
    nlinarith only [hpoint]
  · have hαd : α ≤ d + γ := hαA.trans (hAcap.trans (by linarith only [min_le_left d (2 - d)]))
    have hαhi : α ≤ 2 - d + γ := hαA.trans
      (hAcap.trans (by linarith only [min_le_right d (2 - d)]))
    have hAC : 0 ≤ d / 2 - (α / 2 - γ) := by linarith only [hαd, hγ]
    have hBC : 0 ≤ 1 - d / 2 - (α / 2 - γ) := by linarith only [hαhi, hγ]
    have hAF : 0 ≤ d / 2 - (β / 2 - γ) := by linarith only [hβs, hsd, hγ]
    have hBF : 0 ≤ 1 - d / 2 - (β / 2 - γ) := by linarith only [hβs, hds, hγ]
    have hζBF : ζ ≤ 1 - d / 2 - (β / 2 - γ) := by dsimp only [ζ]; linarith only [hβs, hds, hγ]
    have hζAC : ζ ≤ (d / 2 - (α / 2 - γ)) / 2 := by dsimp only [ζ]; linarith only [hαd, hγ]
    have hs1 : s ≤ 1 := by linarith only [hsd, hds]
    apply scalarGain_of_reflected_excess hK hζ (mul_pos hq hc) hc hc1 (hs.trans_le hsα)
      hα1 hβ (hβs.trans hs1) hAC hBC hAF hBF hζBF hζAC hhzero hhbase hhlip hcoarse hfine
    · linarith only [lt_of_not_ge hpoint]
    · have hh := hbudget.trans (mul_le_mul_of_nonneg_left (min_le_left c (1 - c)) hε.le)
      have heq : ε * c = ζ * (q * c) / (4 * (K + ζ)) := by dsimp only [ε]; ring
      rwa [heq] at hh

/-- A strict pencil profile without a scalar gain has either its original
root slope or a root slope beyond the central cut-price range. -/
theorem root_slope_alternative_of_no_gain
    {h g : ℝ → ℝ} {s d γ K : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hK : 0 ≤ K) (hhzero : h 0 = 0)
    (hhbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hhlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|)
    (hgzero : g 0 = 0) (hgcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hgbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, s * t ≤ g t)
    (hgupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ t)
    (hgstrict : ∀ t ∈ Set.Ioo (0 : ℝ) 1, s * t < g t)
    (hno : ¬ ScalarProfileGain h g s d γ) :
    sSup (rootSlopes g) = s ∨ min d (2 - d) + γ < sSup (rootSlopes g) := by
  by_cases hcap : sSup (rootSlopes g) ≤ min d (2 - d) + γ
  · left
    have hsA : s ≤ sSup (rootSlopes g) := le_csSup (rootSlopes_bddAbove hgupper)
      (show s ∈ rootSlopes g from ⟨1, zero_lt_one, le_rfl, hgbase⟩)
    apply le_antisymm _ hsA
    by_contra hh
    exact hno (scalarGain_of_strict_pencil_central_root hs hγ hsd hds hK hhzero hhbase hhlip
      hgzero hgcont hgbase hgupper hgstrict (lt_of_not_ge hh) hcap)
  · exact Or.inr (lt_of_not_ge hcap)

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
