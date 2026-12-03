-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/ClassicalNestedRootGain.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/ClassicalNestedRootGain.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/ClassicalNestedRootGain.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.BranchProfileCosts

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

theorem classicalNestedCost_expansion (h : ℝ → ℝ)
    (s d γ α β c u v p r : ℝ) :
    classicalNestedCost h α (β / 2 - γ) c u v p r - ((d + s) / 2 - γ) =
      (α * c + β * (1 - c) - s) / 2 + γ * c + (d - α) * c / 2 +
      (d / 2 - (β / 2 - γ)) * u +
      (1 - d / 2 - (β / 2 - γ)) * (1 - c - v) +
      ((α - d) * (u + c - p) + (α - d) * (v + c - r) +
        (h p - d * p) + (h r - d * r)) / 2 := by
  unfold classicalNestedCost classicalWindowCost
  ring

theorem classicalNestedCost_root_expansion (h : ℝ → ℝ)
    (s d γ α β c u v p r : ℝ) :
    classicalNestedCost h α (β / 2 - γ) c u v p r - ((d + s) / 2 - γ) =
      (α * c + β * (1 - c) - s) / 2 + γ * c +
      (α / 2 - (β / 2 - γ)) * u +
      (1 - d / 2 - (β / 2 - γ)) * (1 - c - v) +
      ((h p - α * p) + (α - d) * (v + c - r) + (h r - d * r)) / 2 := by
  unfold classicalNestedCost classicalWindowCost
  ring

/-- Above point dimension d, a genuine classical coarse rate restores
all cut prices. A stronger point lower chord is needed only near zero;
any cut avoiding it pays its macroscopic displacement instead. -/
theorem classicalNestedCost_gap_of_root
    {h : ℝ → ℝ} {s d γ α β c R u v p r : ℝ}
    (hγ : 0 < γ) (hd : 0 ≤ d) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hdα : d ≤ α) (hα1 : α ≤ 1) (hβs : β ≤ s)
    (hR : 0 < R) (hR1 : R ≤ 1) (hc : 0 < c) (hc1 : c < 1)
    (hcR : c ≤ R / 2) (hcγR : c ≤ γ * R / 2)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 - c)
    (hup : u ≤ p) (hpc : p ≤ u + c) (hvr : v ≤ r) (hrc : r ≤ v + c)
    (hbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hroot : ∀ t ∈ Set.Icc (0 : ℝ) R, α * t ≤ h t)
    (hbudget : s - (α * c + β * (1 - c)) ≤ γ * c) :
    (d + s) / 2 - γ + γ * c / 2 ≤
      classicalNestedCost h α (β / 2 - γ) c u v p r := by
  have hp0 : 0 ≤ p := hu.trans hup
  have hp1 : p ≤ 1 := by linarith only [hpc, huv, hv]
  have hr0 : 0 ≤ r := (hu.trans huv).trans hvr
  have hr1 : r ≤ 1 := by linarith only [hrc, hv]
  have hEp := sub_nonneg.mpr (hbase p ⟨hp0, hp1⟩)
  have hEr := sub_nonneg.mpr (hbase r ⟨hr0, hr1⟩)
  have hCleft := mul_nonneg (sub_nonneg.mpr hdα) (show 0 ≤ u + c - p by linarith only [hpc])
  have hCright := mul_nonneg (sub_nonneg.mpr hdα) (show 0 ≤ v + c - r by linarith only [hrc])
  have hBF : 0 ≤ 1 - d / 2 - (β / 2 - γ) := by linarith only [hβs, hds, hγ]
  have hright := mul_nonneg hBF (show 0 ≤ 1 - c - v by linarith only [hv])
  by_cases hpR : p ≤ R
  · have hrootp := sub_nonneg.mpr (hroot p ⟨hp0, hpR⟩)
    have hAF : 0 ≤ α / 2 - (β / 2 - γ) := by linarith only [hdα, hsd, hβs, hγ]
    have hleft := mul_nonneg hAF hu
    have heq := classicalNestedCost_root_expansion h s d γ α β c u v p r
    nlinarith only [heq, hbudget, hrootp, hCright, hEr, hleft, hright]
  · have huR : R / 2 < u := by linarith only [lt_of_not_ge hpR, hpc, hcR]
    have hγu : c ≤ γ * u := by
      have hh := mul_lt_mul_of_pos_left huR hγ
      nlinarith only [hh, hcγR]
    have hAF : γ ≤ d / 2 - (β / 2 - γ) := by linarith only [hsd, hβs]
    have hleft := mul_le_mul_of_nonneg_right hAF hu
    have hαc := mul_le_mul_of_nonneg_right hα1 hc.le
    have hdc := mul_nonneg hd hc.le
    have heq := classicalNestedCost_expansion h s d γ α β c u v p r
    nlinarith only [heq, hbudget, hEp, hEr, hCleft, hCright, hright, hleft, hγu, hαc, hdc, hc]

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
