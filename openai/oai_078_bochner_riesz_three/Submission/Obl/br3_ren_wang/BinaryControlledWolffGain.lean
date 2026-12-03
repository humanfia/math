import Submission.Obl.br3_ren_wang.ControlledWolffGain
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ControlledB
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.ModelBridge
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PrefixConversion
import Submission.Lib.BR3AffineGain.SamplingCore.Scales

/-!
Every positive angular dimension improves the Wolff bound for controlled
point profiles. The accepted removal of sparse caps permits angular
weakening without changing the actual pencil populations. The binary
estimate is converted back to the frozen block-prefix interface with
its allowance fixed before the block length.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.SoftProfiles

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior (BinaryPrefixes)
open Submission.Obl.br3_rw_regularize (blockGrid)

/-- The uncapped real-pencil estimate with all binary point prefixes. -/
theorem binary_controlled_wolff_gain {s d : ℝ}
    (hs : 0 < s) (hd : 0 < d) (hd2 : d < 2) :
    ∃ e ψ η D c : ℝ, 0 < e ∧ 0 < ψ ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (M : ℝ) (T : Plane → Finset Plane), 0 < M →
        Submission.Lib.BR3Incidence.Configuration ρ η s d M P T →
        BinaryPrefixes ρ ψ d P →
        c * ρ ^ (-(d / 2 + e)) * M ≤ ((P.biUnion T).card : ℝ) := by
  let σ := min (s / 2) (min (d / 8) ((2 - d) / 4))
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσs : σ ≤ s / 2 := min_le_left _ _
  have hσd : σ ≤ d / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hσ2 : σ ≤ (2 - d) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨eB, heB, hB⟩ := controlled_wolff_gain (d := d) hσ
    (by linarith only [hσd, hd2]) (by linarith only [hd, hσd])
    (by linarith only [hd2, hσ2])
  have hB' := Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.b_of_bfrozen hB
  obtain ⟨ψ, η, D, c, hψ, hη, hD, hc, hbound⟩ :=
    Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.B.controlled_estimate_real hB'
      hσ (by linarith only [hσd, hd2]) hd hd2.le (show 0 < eB / 2 by positivity)
  refine ⟨eB / 2, ψ, η, D, c, by positivity, hψ, hη, hD, hc, ?_⟩
  intro ρ hρ hρD hρ1 P M T hM cfg hprefix
  have hh := hbound ρ hρ hρD hρ1 P M T hM
    (cfg.weaken hρ hρ1.le le_rfl (by linarith only [hσs, hs]) le_rfl) hprefix
  have heq : -(d / 2 + eB) + eB / 2 = -(d / 2 + eB / 2) := by ring
  simpa only [heq] using hh

/-- The literal frozen controlled-point interface is available throughout
the whole interior point range, with every positive pencil dimension. -/
theorem controlled_wolff_gain_all {s d : ℝ}
    (hs : 0 < s) (hd : 0 < d) (hd2 : d < 2) :
    ∃ e : ℝ, 0 < e ∧ ControlledPower s d (d / 2 + e) := by
  classical
  obtain ⟨e, ψ, η, D, c, he, hψ, hη, hD, hc, hbound⟩ :=
    binary_controlled_wolff_gain hs hd hd2
  refine ⟨e, he, ψ / 2, η, by positivity, hη, ?_⟩
  intro N hN
  obtain ⟨DP, hDP, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (show 0 < ψ / 2 by positivity)
      (show 0 < ((2 : ℝ) ^ N) ^ d by positivity)
  refine ⟨min D DP, c, lt_min hD hDP, hc, ?_⟩
  intro ρ hρ hρD hρ1 n hscale _hprev q hq P m T cfg _hPcap _hmcap _hregP _hregT hprefix
  have hqeq : q = blockGrid N :=
    Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.blockGrid_eq_of_frozen_formula
      N q hq
  subst q
  have hbudget : ρ ^ (-(ψ / 2)) * ((2 : ℝ) ^ N) ^ d ≤ ρ ^ (-ψ) := by
    calc
      _ = (((2 : ℝ) ^ N) ^ d * ρ ^ (ψ / 2)) * ρ ^ (-ψ) := by
        have hp : ρ ^ (ψ / 2) * ρ ^ (-ψ) = ρ ^ (-(ψ / 2)) := by
          rw [← Real.rpow_add hρ]
          congr 1
          ring
        rw [← hp]
        ring
      _ ≤ 1 * ρ ^ (-ψ) := mul_le_mul_of_nonneg_right
        (hsmall ρ hρ (hρD.trans_le (min_le_right _ _))) (by positivity)
      _ = _ := one_mul _
  have hp := Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.binary_prefixes_of_block
    hρ hd.le hN hscale hbudget P cfg.2.2.1 hprefix
  exact hbound ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1 P m T
    (Nat.cast_pos.mpr cfg.2.2.2.2.1) cfg.toIncidence hp

end Submission.Obl.br3_ren_wang.SoftProfiles
