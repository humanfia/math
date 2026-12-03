-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/ControlledWindowRounding.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/ControlledWindowRounding.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit 8fef10cb,
-- file Submission/Obl/br3_ren_wang/ControlledWindowRounding.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.ControlledJoinedClock

/-!
A controlled B gain survives simultaneous profile errors and arbitrary
small changes of both window endpoints, with its actual new dimension.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- The clocks, gain and tolerance are fixed before the perturbed
profile and before the two new endpoint clocks. This is the form needed
for rounding to any sufficiently fine original integer grid. -/
theorem controlledPointWindowGain_robust_to_profile_and_clocks
    {h : ℝ → ℝ} {s d γ K ε₀ ε eB lo hi : ℝ}
    (hK : 0 ≤ K) (hε₀ : 0 ≤ ε₀)
    (hlip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |h u - h v| ≤ K * |u - v|)
    (hgain : ControlledPointWindowGain h s d γ ε₀ eB)
    (hε : ε₀ < ε) (hlo : lo < d) (hhi : d + ε₀ < hi) :
    ∃ a c e δ : ℝ, 0 ≤ a ∧ 0 < c ∧ a + c < 1 ∧ 0 < e ∧ 0 < δ ∧
      ∀ h' : ℝ → ℝ,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, |h' t - h t| ≤ δ) →
        ∀ A B : ℝ, 0 ≤ A → A < B → B < 1 → |A - a| ≤ δ → |B - (a + c)| ≤ δ →
        ∃ D' : ℝ, lo ≤ D' ∧ D' ≤ hi ∧
          D' * (B - A) = h' B - h' A ∧
          (∀ t ∈ Set.Icc (0 : ℝ) (B - A),
            |h' (A + t) - h' A - D' * t| ≤ ε * (B - A)) ∧
          ∀ p q u v : ℝ, 0 ≤ p → p ≤ q → q ≤ A →
            B ≤ u → u ≤ v → v ≤ 1 →
            (d + s) / 2 - γ + e ≤ controlledJoinedCost h' s γ eB A B D' p q u v := by
  obtain ⟨a, c, D, e, ha, hc, hac, hDlo, hDhi, he, hD, hchord, hcost⟩ := hgain
  let Q := 1 + K + |D|
  let C := 5 * K + 4 * |s / 2 - γ| + 9 + 2 * |s / 2 - γ + eB|
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hεpos : 0 < ε := hε₀.trans_lt hε
  have hgapε : 0 < ε - ε₀ := sub_pos.mpr hε
  have hgaplo : 0 < d - lo := sub_pos.mpr hlo
  have hgaphi : 0 < hi - d - ε₀ := by linarith only [hhi]
  let δ := min (min (c / 4) (e / (2 * C)))
    (min ((d - lo) * c / (8 * Q))
      (min ((hi - d - ε₀) * c / (8 * Q)) ((ε - ε₀) * c / (8 * Q + 4 * ε))))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδc : δ ≤ c / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδe : δ * (2 * C) ≤ e := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp
    ((min_le_left _ _).trans (min_le_right _ _))
  have hδlo : δ * (8 * Q) ≤ (d - lo) * c := (le_div_iff₀ (by positivity : 0 < 8 * Q)).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have hδhi : δ * (8 * Q) ≤ (hi - d - ε₀) * c := (le_div_iff₀ (by positivity : 0 < 8 * Q)).mp
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδε : δ * (8 * Q + 4 * ε) ≤ (ε - ε₀) * c :=
    (le_div_iff₀ (by positivity : 0 < 8 * Q + 4 * ε)).mp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨a, c, e / 2, δ, ha, hc, hac, half_pos he, hδ, ?_⟩
  intro h' hclose A B hA hAB hB hAa hBb
  let D' := (h' B - h' A) / (B - A)
  have hlenpos : 0 < B - A := sub_pos.mpr hAB
  have hD' : D' * (B - A) = h' B - h' A := div_mul_cancel₀ _ hlenpos.ne'
  have hlength : c - 2 * δ ≤ B - A := by
    have haa := (abs_le.mp hAa).2
    have hbb := (abs_le.mp hBb).1
    linarith only [haa, hbb]
  have hhalf : c / 2 ≤ B - A := by linarith only [hlength, hδc]
  have hslope := actual_moved_chord_slope_close hK hclose hlip ha hc.le hac.le
    hA hAB.le hB.le hAa hBb hD hD'
  change |D' - D| * (B - A) ≤ 2 * Q * δ at hslope
  have hsl : -(2 * Q * δ) ≤ (D' - D) * (B - A) ∧
      (D' - D) * (B - A) ≤ 2 * Q * δ := by
    rw [← abs_of_nonneg hlenpos.le, ← abs_mul, abs_le] at hslope
    exact hslope
  have hQδ : 0 ≤ Q * δ := mul_nonneg hQ.le hδ.le
  have hD'lo : lo ≤ D' := by
    have hm := mul_le_mul_of_nonneg_right hDlo hlenpos.le
    have hs := mul_le_mul_of_nonneg_left hhalf hgaplo.le
    by_contra! hbad
    have hn := mul_pos (sub_pos.mpr hbad) hlenpos
    nlinarith only [hm, hs, hsl.1, hδlo, hn, hQδ]
  have hD'hi : D' ≤ hi := by
    have hm := mul_le_mul_of_nonneg_right hDhi hlenpos.le
    have hs := mul_le_mul_of_nonneg_left hhalf hgaphi.le
    by_contra! hbad
    have hn := mul_pos (sub_pos.mpr hbad) hlenpos
    nlinarith only [hm, hs, hsl.2, hδhi, hn, hQδ]
  refine ⟨D', hD'lo, hD'hi, hD', ?_, ?_⟩
  · intro t ht
    have hh := actual_moved_chord_control_close hK hclose hlip ha hc.le hac.le
      hA hAB.le hB.le hAa hBb hD hD' hchord t ht
    change |h' (A + t) - h' A - D' * t| ≤ ε₀ * c + 4 * Q * δ at hh
    have hm := mul_le_mul_of_nonneg_left hlength hεpos.le
    have hnonneg := mul_nonneg (show 0 ≤ 4 * Q + 2 * ε by positivity) hδ.le
    nlinarith only [hh, hm, hδε, hnonneg]
  · intro p q u v hp hpq hqA hBu huv hv
    obtain ⟨p₀, q₀, u₀, v₀, hp₀, hpq₀, hq₀, hu₀, huv₀, hv₀, hclosecost⟩ :=
      controlled_joined_cost_close_with_clocks (s := s) (γ := γ) (eB := eB)
        hK hclose hlip ha hc.le hac.le hA hAB.le hB.le hAa hBb hD hD'
        hp hpq hqA hBu huv hv
    have hh := hcost p₀ q₀ u₀ v₀ hp₀ hpq₀ hq₀ hu₀ huv₀ hv₀
    have heq : controlledJoinedCost h s γ eB a (a + c) D p₀ q₀ u₀ v₀ =
        windowCost h (s / 2 - γ) 0 a p₀ q₀ + ((D + s) / 2 - γ + eB) * c +
          windowCost h (s / 2 - γ) (a + c) 1 u₀ v₀ := by
      unfold controlledJoinedCost
      rw [show a + c - a = c by ring]
    rw [← heq] at hh
    have hd := (abs_le.mp hclosecost).1
    change -(C * δ) ≤ _ at hd
    linarith only [hh, hd, hδe]

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
