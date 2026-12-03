-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/ControlledWindowStability.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/ControlledWindowStability.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit 8fef10cb,
-- file Submission/Obl/br3_ren_wang/ControlledWindowStability.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.ControlledPointWindowCost

/-!
Stability of a controlled point chord and its joined head/B/tail cost.
The point dimension is recomputed from the actual perturbed chord.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- The ordinary window cost has point sup-norm sensitivity two. -/
theorem windowCost_point_close {h h' : ℝ → ℝ} {δ k a b p q : ℝ}
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h' t - h t| ≤ δ)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hap : a ≤ p) (hpq : p ≤ q) (hqb : q ≤ b) :
    |windowCost h' k a b p q - windowCost h k a b p q| ≤ 2 * δ := by
  have hda := abs_le.mp (hclose a ⟨ha, hap.trans (hpq.trans (hqb.trans hb))⟩)
  have hdp := abs_le.mp (hclose p ⟨ha.trans hap, hpq.trans (hqb.trans hb)⟩)
  have hdq := abs_le.mp (hclose q ⟨(ha.trans hap).trans hpq, hqb.trans hb⟩)
  unfold windowCost
  rw [abs_le]
  constructor <;> linarith only [hda.1, hda.2, hdp.1, hdp.2, hdq.1, hdq.2]

/-- Changes in the actual chord slope are measured on its own length. -/
theorem actual_chord_slope_close {h h' : ℝ → ℝ} {δ a c D D' : ℝ}
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h' t - h t| ≤ δ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c ≤ 1)
    (hD : D * c = h (a + c) - h a)
    (hD' : D' * c = h' (a + c) - h' a) : |D' - D| * c ≤ 2 * δ := by
  have hda := abs_le.mp (hclose a ⟨ha, by linarith only [hc, hac]⟩)
  have hdb := abs_le.mp (hclose (a + c) ⟨by linarith only [ha, hc], hac⟩)
  rw [← abs_of_nonneg hc, ← abs_mul, abs_le]
  constructor <;> nlinarith only [hda.1, hda.2, hdb.1, hdb.2, hD, hD']

/-- Whole chord control survives a profile perturbation after the
slope has been recomputed from the perturbed endpoints. -/
theorem actual_chord_control_close {h h' : ℝ → ℝ} {δ ε a c D D' : ℝ}
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h' t - h t| ≤ δ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c ≤ 1)
    (hD : D * c = h (a + c) - h a)
    (hD' : D' * c = h' (a + c) - h' a)
    (hchord : ∀ t ∈ Set.Icc (0 : ℝ) c, |h (a + t) - h a - D * t| ≤ ε * c) :
    ∀ t ∈ Set.Icc (0 : ℝ) c,
      |h' (a + t) - h' a - D' * t| ≤ ε * c + 4 * δ := by
  have hsl := actual_chord_slope_close hclose ha hc hac hD hD'
  intro t ht
  have hda := abs_le.mp (hclose a ⟨ha, by linarith only [hc, hac]⟩)
  have hdt := abs_le.mp (hclose (a + t) ⟨by linarith only [ha, ht.1], by linarith only [hac, ht.2]⟩)
  have hpoint := abs_le.mp (hchord t ht)
  have hslope : |(D' - D) * t| ≤ 2 * δ := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)).trans hsl
  rw [abs_le] at hslope ⊢
  constructor <;> nlinarith only [hda.1, hda.2, hdt.1, hdt.2,
    hpoint.1, hpoint.2, hslope.1, hslope.2]

/-- Recomputing the B chord dimension costs only one extra profile
error on top of the two ordinary windows. -/
theorem controlled_joined_cost_close
    {h h' : ℝ → ℝ} {δ s γ eB a c D D' p q u v : ℝ}
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h' t - h t| ≤ δ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c ≤ 1)
    (hD : D * c = h (a + c) - h a)
    (hD' : D' * c = h' (a + c) - h' a)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hqa : q ≤ a)
    (hu : a + c ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    |(windowCost h' (s / 2 - γ) 0 a p q + ((D' + s) / 2 - γ + eB) * c +
        windowCost h' (s / 2 - γ) (a + c) 1 u v) -
      (windowCost h (s / 2 - γ) 0 a p q + ((D + s) / 2 - γ + eB) * c +
        windowCost h (s / 2 - γ) (a + c) 1 u v)| ≤ 5 * δ := by
  have hhead := abs_le.mp (windowCost_point_close (k := s / 2 - γ) hclose (a := 0) (b := a) le_rfl
    (by linarith only [hc, hac]) hp hpq hqa)
  have htail := abs_le.mp (windowCost_point_close (k := s / 2 - γ) hclose
    (by linarith only [ha, hc]) (by rfl : (1 : ℝ) ≤ 1) hu huv hv)
  have hda := abs_le.mp (hclose a ⟨ha, by linarith only [hc, hac]⟩)
  have hdb := abs_le.mp (hclose (a + c) ⟨by linarith only [ha, hc], hac⟩)
  rw [abs_le]
  constructor <;> nlinarith only [hhead.1, hhead.2, htail.1, htail.2,
    hda.1, hda.2, hdb.1, hdb.2, hD, hD']

/-- The robust B scheme keeps its actual clock but allows its recomputed
chord dimension to move inside a fixed open interval. -/
def ApproximateControlledPointWindowGain (h : ℝ → ℝ)
    (s d γ ε eB lo hi e : ℝ) : Prop :=
  ∃ a c D : ℝ, 0 ≤ a ∧ 0 < c ∧ a + c < 1 ∧
    lo ≤ D ∧ D ≤ hi ∧ D * c = h (a + c) - h a ∧
    (∀ t ∈ Set.Icc (0 : ℝ) c, |h (a + t) - h a - D * t| ≤ ε * c) ∧
    ∀ p q u v : ℝ, 0 ≤ p → p ≤ q → q ≤ a →
      a + c ≤ u → u ≤ v → v ≤ 1 →
      (d + s) / 2 - γ + e ≤
        windowCost h (s / 2 - γ) 0 a p q +
        ((D + s) / 2 - γ + eB) * c +
        windowCost h (s / 2 - γ) (a + c) 1 u v

/-- Every strict B witness has a positive profile neighborhood with its
true chord dimensions in a prescribed containing interval. -/
theorem controlledPointWindowGain_stable
    {h : ℝ → ℝ} {s d γ ε₀ ε eB lo hi : ℝ}
    (hgain : ControlledPointWindowGain h s d γ ε₀ eB)
    (hε : ε₀ < ε) (hlo : lo < d) (hhi : d + ε₀ < hi) :
    ∃ e δ : ℝ, 0 < e ∧ 0 < δ ∧ ∀ h' : ℝ → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |h' t - h t| ≤ δ) →
      ApproximateControlledPointWindowGain h' s d γ ε eB lo hi e := by
  obtain ⟨a, c, D, e, ha, hc, hac, hDlo, hDhi, he, hD, hchord, hcost⟩ := hgain
  let δ := min (min (e / 10) ((ε - ε₀) * c / 4))
    (min ((d - lo) * c / 4) ((hi - d - ε₀) * c / 4))
  have hgapε : 0 < ε - ε₀ := sub_pos.mpr hε
  have hgaplo : 0 < d - lo := sub_pos.mpr hlo
  have hgaphigh : 0 < hi - d - ε₀ := by linarith only [hhi]
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδe : δ ≤ e / 10 := (min_le_left _ _).trans (min_le_left _ _)
  have hδε : δ ≤ (ε - ε₀) * c / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδlo : δ ≤ (d - lo) * c / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδhi : δ ≤ (hi - d - ε₀) * c / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e / 2, δ, half_pos he, hδ, ?_⟩
  intro h' hclose
  let D' := (h' (a + c) - h' a) / c
  have hD' : D' * c = h' (a + c) - h' a := div_mul_cancel₀ _ hc.ne'
  have hsl := actual_chord_slope_close hclose ha hc.le hac.le hD hD'
  have hsl' : -(2 * δ) ≤ (D' - D) * c ∧ (D' - D) * c ≤ 2 * δ := by
    rw [← abs_of_nonneg hc.le, ← abs_mul, abs_le] at hsl
    exact hsl
  have hD'lo : lo ≤ D' := by
    have hh := mul_le_mul_of_nonneg_right hDlo hc.le
    nlinarith only [hh, hsl'.1, hδlo, hc, hlo]
  have hD'hi : D' ≤ hi := by
    have hh := mul_le_mul_of_nonneg_right hDhi hc.le
    nlinarith only [hh, hsl'.2, hδhi, hc, hhi]
  refine ⟨a, c, D', ha, hc, hac, hD'lo, hD'hi, hD', ?_, ?_⟩
  · intro t ht
    have hh := actual_chord_control_close hclose ha hc.le hac.le hD hD' hchord t ht
    linarith only [hh, hδε]
  · intro p q u v hp hpq hqa hu huv hv
    have hh := hcost p q u v hp hpq hqa hu huv hv
    have hdiff := (abs_le.mp (controlled_joined_cost_close (s := s) (γ := γ) (eB := eB) hclose ha hc.le hac.le hD hD'
      hp hpq hqa hu huv hv)).1
    linarith only [hh, hdiff, hδe]

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
