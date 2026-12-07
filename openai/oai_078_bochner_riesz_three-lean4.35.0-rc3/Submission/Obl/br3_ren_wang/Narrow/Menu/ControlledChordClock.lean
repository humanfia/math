-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/ControlledChordClock.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/ControlledChordClock.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit 8fef10cb,
-- file Submission/Obl/br3_ren_wang/ControlledChordClock.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.WindowClockStability

/-! Actual chord control after simultaneous profile and clock changes. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- Every point in a nearby interval lies near a point in the old one. -/
theorem exists_interval_point_close {a b A B x δ : ℝ}
    (hab : a ≤ b) (hx : x ∈ Set.Icc A B)
    (hAa : |A - a| ≤ δ) (hBb : |B - b| ≤ δ) :
    ∃ y ∈ Set.Icc a b, |x - y| ≤ δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hAa
  by_cases hxa : x < a
  · refine ⟨a, ⟨le_rfl, hab⟩, ?_⟩
    rw [abs_of_nonpos (by linarith only [hxa])]
    have hh := (abs_le.mp hAa).1
    linarith only [hx.1, hh]
  by_cases hbx : b < x
  · refine ⟨b, ⟨hab, le_rfl⟩, ?_⟩
    rw [abs_of_nonneg (by linarith only [hbx])]
    have hh := (abs_le.mp hBb).2
    linarith only [hx.2, hh]
  · exact ⟨x, ⟨le_of_not_gt hxa, le_of_not_gt hbx⟩, by simpa only [sub_self, abs_zero] using hδ⟩

/-- The actual chord slope changes by a quantity bounded on the new
window length, even when both endpoints move. -/
theorem actual_moved_chord_slope_close
    {h h' : ℝ → ℝ} {δ K a c A B D D' : ℝ}
    (hK : 0 ≤ K)
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h' t - h t| ≤ δ)
    (hlip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |h u - h v| ≤ K * |u - v|)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c ≤ 1)
    (hA : 0 ≤ A) (hAB : A ≤ B) (hB : B ≤ 1)
    (hAa : |A - a| ≤ δ) (hBb : |B - (a + c)| ≤ δ)
    (hD : D * c = h (a + c) - h a)
    (hD' : D' * (B - A) = h' B - h' A) :
    |D' - D| * (B - A) ≤ 2 * (1 + K + |D|) * δ := by
  have hda := abs_le.mp (profile_observation_close hK hclose hlip
    ⟨hA, hAB.trans hB⟩ ⟨ha, by linarith only [hc, hac]⟩ hAa)
  have hdb := abs_le.mp (profile_observation_close hK hclose hlip
    ⟨hA.trans hAB, hB⟩ ⟨by linarith only [ha, hc], hac⟩ hBb)
  have hlen : |(B - A) - c| ≤ 2 * δ := by
    have haa := abs_le.mp hAa
    have hbb := abs_le.mp hBb
    rw [abs_le]
    constructor <;> linarith only [haa.1, haa.2, hbb.1, hbb.2]
  have hangle : |D * ((B - A) - c)| ≤ 2 * |D| * δ := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_left hlen (abs_nonneg D)
    nlinarith only [hh]
  have hang := abs_le.mp hangle
  rw [← abs_of_nonneg (sub_nonneg.mpr hAB), ← abs_mul, abs_le]
  constructor <;> nlinarith only [hda.1, hda.2, hdb.1, hdb.2, hang.1, hang.2, hD, hD']

/-- A whole controlled chord remains controlled on a nearby clock,
with the dimension recomputed from the new profile and new endpoints. -/
theorem actual_moved_chord_control_close
    {h h' : ℝ → ℝ} {δ K ε a c A B D D' : ℝ}
    (hK : 0 ≤ K)
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h' t - h t| ≤ δ)
    (hlip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |h u - h v| ≤ K * |u - v|)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c ≤ 1)
    (hA : 0 ≤ A) (hAB : A ≤ B) (hB : B ≤ 1)
    (hAa : |A - a| ≤ δ) (hBb : |B - (a + c)| ≤ δ)
    (hD : D * c = h (a + c) - h a)
    (hD' : D' * (B - A) = h' B - h' A)
    (hchord : ∀ t ∈ Set.Icc (0 : ℝ) c, |h (a + t) - h a - D * t| ≤ ε * c) :
    ∀ t ∈ Set.Icc (0 : ℝ) (B - A),
      |h' (A + t) - h' A - D' * t| ≤ ε * c + 4 * (1 + K + |D|) * δ := by
  have hsl := actual_moved_chord_slope_close hK hclose hlip ha hc hac hA hAB hB hAa hBb hD hD'
  intro t ht
  have hxt : A + t ∈ Set.Icc A B := ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  obtain ⟨y, hy, hxy⟩ := exists_interval_point_close (show a ≤ a + c by linarith only [hc]) hxt hAa hBb
  have hdy := abs_le.mp (profile_observation_close hK hclose hlip
    ⟨hA.trans hxt.1, hxt.2.trans hB⟩ ⟨ha.trans hy.1, hy.2.trans hac⟩ hxy)
  have hda := abs_le.mp (profile_observation_close hK hclose hlip
    ⟨hA, hAB.trans hB⟩ ⟨ha, by linarith only [hc, hac]⟩ hAa)
  have hpoint := abs_le.mp (hchord (y - a) ⟨by linarith only [hy.1], by linarith only [hy.2]⟩)
  rw [show a + (y - a) = y by ring] at hpoint
  have hdist : |t - (y - a)| ≤ 2 * δ := by
    have hx := abs_le.mp hxy
    have haa := abs_le.mp hAa
    rw [abs_le]
    constructor <;> linarith only [hx.1, hx.2, haa.1, haa.2]
  have hangle : |D * (t - (y - a))| ≤ 2 * |D| * δ := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_left hdist (abs_nonneg D)
    nlinarith only [hh]
  have hang := abs_le.mp hangle
  have hslope : |(D' - D) * t| ≤ 2 * (1 + K + |D|) * δ := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)).trans hsl
  rw [abs_le] at hslope ⊢
  constructor <;> nlinarith only [hda.1, hda.2, hdy.1, hdy.2,
    hpoint.1, hpoint.2, hang.1, hang.2, hslope.1, hslope.2]

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
