import Submission.P2M.Context_765fbdb2b7e9458d92d17515ebaa897b
import Submission.Definitions.Def_Geometry_Equichordal_FanCoordinates
import Mathlib.Tactic
                                                          
                     

open Geometry.Equichordal

/- The two triangle estimates keep the positive denominator lower bound explicit. -/
theorem _root_.P2M_Sol_21ee1ebca274405ca3112f13ac57de32.solution (b c x : ℂ) (d ε : ℝ) (hd : 0 < d)
    (hcm : d ≤ ‖c - b‖) (hcp : d ≤ ‖c + b‖)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hxc : ‖x - c‖ ≤ ε * d) :
    x + b ≠ 0 ∧
      ‖fanSlopeTransfer b x‖ ≤
        ‖fanSlopeTransfer b c‖ * ((1 + ε) / (1 - ε)) := by
  have hcp0 : 0 < ‖c + b‖ := hd.trans_le hcp
  have hε : 0 < 1 - ε := by linarith
  have hupper : ‖x - b‖ ≤ ‖c - b‖ * (1 + ε) := by
    have hh := norm_add_le (x - c) (c - b)
    rw [show x - c + (c - b) = x - b by ring] at hh
    have he := mul_le_mul_of_nonneg_left hcm hε0
    calc
      ‖x - b‖ ≤ ‖x - c‖ + ‖c - b‖ := hh
      _ ≤ ε * ‖c - b‖ + ‖c - b‖ := add_le_add (hxc.trans he) le_rfl
      _ = ‖c - b‖ * (1 + ε) := by ring
  have hlower : ‖c + b‖ * (1 - ε) ≤ ‖x + b‖ := by
    have hh := norm_sub_le (x + b) (x - c)
    rw [show x + b - (x - c) = c + b by ring] at hh
    have he := mul_le_mul_of_nonneg_left hcp hε0
    have hcp_le : ‖c + b‖ ≤ ‖x + b‖ + ε * ‖c + b‖ :=
      hh.trans (add_le_add le_rfl (hxc.trans he))
    linarith only [hcp_le]
  have hxpos : 0 < ‖x + b‖ := (mul_pos hcp0 hε).trans_le hlower
  refine ⟨norm_pos_iff.1 hxpos, ?_⟩
  unfold fanSlopeTransfer
  rw [norm_div, norm_div]
  calc
    ‖x - b‖ / ‖x + b‖ ≤
        (‖c - b‖ * (1 + ε)) / (‖c + b‖ * (1 - ε)) := by
      apply (div_le_div_iff₀ hxpos (mul_pos hcp0 hε)).2
      exact mul_le_mul hupper hlower (mul_pos hcp0 hε).le
        (mul_nonneg (norm_nonneg _) (add_nonneg zero_le_one hε0))
    _ = (‖c - b‖ / ‖c + b‖) * ((1 + ε) / (1 - ε)) := by
      exact (div_mul_div_comm _ _ _ _).symm

