import Submission.Obl.br3_ren_wang.SoftProfiles.ActualControlled
import Submission.Obl.br3_ren_wang.SoftProfiles.BalancedPrepared
import Submission.Lib.BR3Wolff

/-!
An unconditional controlled-point improvement of the two-lines exponent.
The primal rate is the accepted Wolff estimate. Accepted joint pruning
prepares its actual graph; the accepted epsilon theorem on the actual
dual pair improves it. No global smaller-defect rate family is assumed.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.SoftProfiles

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3TwoSided (Rate)
open Submission.Lib.BR3PreparedDualGain (prepared_gain_of_dual_dimension_gain)

/-- The actual two-lines estimate in the exact natural-pencil rate API. -/
theorem wolff_rate {s d : ℝ} (hs : 0 < s) (hd : 0 < d) : Rate s d (d / 2) := by
  intro α hα
  obtain ⟨η, D, c, hη, hD, hc, hbound⟩ :=
    Submission.Lib.BR3Wolff.wolff_estimate s d α hs hd hα
  refine ⟨η, D, c, hη, hD, hc, ?_⟩
  intro ρ hρ hρD P m T cfg
  simpa only [neg_div] using hbound ρ hρ hρD P m T cfg.toIncidence

/-- Every controlled point configuration in this strict range improves
the Wolff exponent, with an arbitrary original pencil profile. The
gain, prefix allowance and tolerance all precede the block length. -/
theorem controlled_wolff_gain {s d : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hsd : 2 * s < d) (hd : d < 2 - s) :
    ∃ e : ℝ, 0 < e ∧ ControlledPower s d (d / 2 + e) := by
  have hdpos : 0 < d := by linarith only [hs, hsd]
  have hd2 : d < 2 := by linarith only [hs, hd]
  have hst : s < d / 2 := by linarith only [hsd]
  have htd : d / 2 < d := by linarith only [hdpos]
  have ht1 : d / 2 < 1 := by linarith only [hd2]
  have hσ : 0 < d - d / 2 := by linarith only [hdpos]
  have hσ1 : d - d / 2 < 1 := by linarith only [hd2]
  have hσΔ : d - d / 2 < s + d / 2 := by linarith only [hs]
  have hΔ : s + d / 2 ≤ 2 - (d - d / 2) := by linarith only [hd]
  obtain ⟨g, hg, hgain⟩ := actual_dimension_gain hσ hσ1 hσΔ hΔ
  obtain ⟨ε, e, ηG, DG, c, hε, he, hηG, hDG, hc, hprepared⟩ :=
    prepared_gain_of_dual_dimension_gain (by linarith : s ≤ 2) hd2.le
      (by linarith : 0 ≤ s + d / 2) (by linarith : s + d / 2 ≤ 2)
      hgain (by linarith only [hg])
  obtain ⟨ψ, ηJ, hψ, hηJ, hprune⟩ := actual_joint_pruning_input s d (d / 2)
    hs hs1 hst htd hd2 ht1 (wolff_rate hs hdpos) ε hε
  let η := min ηG ηJ
  have hη : 0 < η := lt_min hηG hηJ
  have hηG' : η ≤ ηG := min_le_left _ _
  have hηJ' : η ≤ ηJ := min_le_right _ _
  refine ⟨e, he, ψ, η, hψ, hη, ?_⟩
  intro N hN
  obtain ⟨DJ, hDJ, hpruneN⟩ := hprune N hN
  refine ⟨min DG DJ, c, lt_min hDG hDJ, hc, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev q hq P m T cfg hPcap hmcap hregP hregT hprefix
  have hcap {b z v : ℝ} (hz : z ≤ ρ ^ (-b - η)) (hv : η ≤ v) :
      z ≤ ρ ^ (-b - v) := hz.trans
    (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hv]))
  obtain ⟨G, hG⟩ := hpruneN ρ hρ (hρD.trans_le (min_le_right _ _)) hρ1
    n hscale hprev q hq P m T (cfg.weaken hρ hρ1.le hηJ')
    (hcap hPcap hηJ') (hcap hmcap hηJ') hregP hregT hprefix
  have hG' : Prepared ρ ε s d (d / 2) N n q P m T G := hG
  exact hprepared ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1 P m T G
    (cfg.weaken hρ hρ1.le hηG') (hcap hPcap hηG') (hcap hmcap hηG')
    hG'.1 hG'.2.1 hG'.2.2.1 hG'.reverse_fibre_bound

end Submission.Obl.br3_ren_wang.SoftProfiles
