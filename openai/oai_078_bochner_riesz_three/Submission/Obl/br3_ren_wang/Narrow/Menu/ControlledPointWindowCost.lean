-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/ControlledPointWindowCost.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/ControlledPointWindowCost.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/ControlledPointWindowCost.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.ScalarProfileGain

/-!
The scalar cost of a controlled B window with ordinary head and tail.
Its slope is the actual point chord slope; the boundary point excess
is charged exactly once in joining the ordinary tail.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- Ordinary cuts on any subwindow pay the baseline less its actual
starting point excess. No lower chord on the subwindow is assumed. -/
theorem windowCost_lower_with_starting_excess
    {h : ℝ → ℝ} {d k a b p q : ℝ}
    (hA : 0 ≤ d / 2 - k) (hB : 0 ≤ 1 - d / 2 - k)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hap : a ≤ p) (hpq : p ≤ q) (hqb : q ≤ b)
    (hbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t) :
    (d / 2 + k) * (b - a) - (h a - d * a) ≤ windowCost h k a b p q := by
  have hp := hbase p ⟨ha.trans hap, hpq.trans (hqb.trans hb)⟩
  have hq := hbase q ⟨(ha.trans hap).trans hpq, hqb.trans hb⟩
  have hleft := mul_nonneg hA (sub_nonneg.mpr hap)
  have hright := mul_nonneg hB (sub_nonneg.mpr hqb)
  unfold windowCost
  nlinarith only [hp, hq, hleft, hright]

/-- An actual controlled point window with its true chord dimension,
followed and preceded by arbitrary ordinary soft cuts. -/
def ControlledPointWindowGain (h : ℝ → ℝ) (s d γ ε eB : ℝ) : Prop :=
  ∃ a c D e : ℝ, 0 ≤ a ∧ 0 < c ∧ a + c < 1 ∧
    d ≤ D ∧ D ≤ d + ε ∧ 0 < e ∧
    D * c = h (a + c) - h a ∧
    (∀ t ∈ Set.Icc (0 : ℝ) c, |h (a + t) - h a - D * t| ≤ ε * c) ∧
    ∀ p q u v : ℝ, 0 ≤ p → p ≤ q → q ≤ a →
      a + c ≤ u → u ≤ v → v ≤ 1 →
      (d + s) / 2 - γ + e ≤
        windowCost h (s / 2 - γ) 0 a p q +
        ((D + s) / 2 - γ + eB) * c +
        windowCost h (s / 2 - γ) (a + c) 1 u v

/-- Whole upper flatness at a point contact makes the B improvement
larger than the exact joining cost of the ordinary tail. -/
theorem controlledPointWindowGain_of_flat_window
    {h : ℝ → ℝ} {s d γ ε eB a c : ℝ}
    (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hε : 0 ≤ ε) (heB : 0 < eB) (hεB : ε ≤ eB)
    (ha : 0 ≤ a) (hc : 0 < c) (hac : a + c < 1)
    (hzero : h 0 = 0)
    (hbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hcontact : h a = d * a)
    (hflat : ∀ t ∈ Set.Icc (0 : ℝ) c,
      h (a + t) - d * (a + t) ∈ Set.Icc 0 (ε * c)) :
    ControlledPointWindowGain h s d γ ε eB := by
  let D := (h (a + c) - h a) / c
  have hDc : D * c = h (a + c) - h a := by
    dsimp only [D]
    exact div_mul_cancel₀ _ hc.ne'
  have hend := hflat c ⟨hc.le, le_rfl⟩
  have hDlo : d ≤ D := by nlinarith only [hDc, hend.1, hcontact, hc]
  have hDhi : D ≤ d + ε := by nlinarith only [hDc, hend.2, hcontact, hc]
  have hA : 0 ≤ d / 2 - (s / 2 - γ) := by linarith only [hγ, hsd]
  have hB : 0 ≤ 1 - d / 2 - (s / 2 - γ) := by linarith only [hγ, hds]
  refine ⟨a, c, D, eB * c / 2, ha, hc, hac, hDlo, hDhi, by positivity, hDc, ?_, ?_⟩
  · intro t ht
    have hE := hflat t ht
    have hslope0 := mul_nonneg (sub_nonneg.mpr hDlo) ht.1
    have hslope1 : (D - d) * t ≤ ε * c :=
      (mul_le_mul_of_nonneg_right (by linarith only [hDhi] : D - d ≤ ε) ht.1).trans
        (mul_le_mul_of_nonneg_left ht.2 hε)
    rw [abs_le]
    constructor <;> nlinarith only [hE.1, hE.2, hslope0, hslope1, hcontact]
  · intro p q u v hp hpq hq hu huv hv
    have hhead := windowCost_lower_with_starting_excess hA hB (a := 0) (b := a)
      le_rfl (by linarith only [hac, hc]) hp hpq hq hbase
    have htail := windowCost_lower_with_starting_excess hA hB (a := a + c) (b := 1)
      (by linarith only [ha, hc]) le_rfl hu huv hv hbase
    rw [hzero] at hhead
    have herr := mul_le_mul_of_nonneg_right hεB hc.le
    nlinarith only [hhead, htail, hDc, hcontact, hend.2, herr]

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
