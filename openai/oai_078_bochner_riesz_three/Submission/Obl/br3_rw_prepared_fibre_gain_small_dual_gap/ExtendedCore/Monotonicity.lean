-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/Monotonicity.lean.
-- Existing source and provenance comments are retained below.
-- Adapted from this same LOT obligation o202, x0754 commit ac5dbc8; the structural pruning import is now accepted o203.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.Config

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore

theorem loss_power_mono {ρ η η' : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : η ≤ η') : ρ ^ (-η) ≤ ρ ^ (-η') := by
  exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (neg_le_neg hη)

theorem sparse_power_mono {ρ η η' a : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : η ≤ η') : ρ ^ (-a - η) ≤ ρ ^ (-a - η') := by
  exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)

theorem cfg_mono {ρ η η' s d : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : η ≤ η') (h : Cfg ρ η s d P m T) : Cfg ρ η' s d P m T := by
  rcases h with ⟨hP, hbox, hsep, hball, hm, hT⟩
  have hp := loss_power_mono hρ hρ1 hη
  refine ⟨hP, hbox, hsep, ?_, hm, ?_⟩
  · intro z r hr hr1
    exact (hball z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (hρ.le.trans hr) d))
      (Nat.cast_nonneg _))
  · intro x hx
    rcases hT x hx with ⟨hcard, htbox, htsep, htball, hinc⟩
    refine ⟨hcard, htbox, htsep, ?_, hinc⟩
    intro z r hr hr1
    exact (htball z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (hρ.le.trans hr) s))
      (Nat.cast_nonneg _))

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore
