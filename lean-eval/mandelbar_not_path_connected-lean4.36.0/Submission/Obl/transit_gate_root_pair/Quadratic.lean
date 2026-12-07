import Submission.Port.RealIrreducible
import Mathlib

noncomputable section

namespace Submission.Obl.transit_gate_root_pair

lemma quadratic_split (A B : ℂ) :
    ∃ x y : ℂ, ∀ w : ℂ, w ^ 2 + B * w + A = (w - x) * (w - y) := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (B ^ 2 / 4 - A) (by decide : 0 < 2)
  refine ⟨-B / 2 + d, -B / 2 - d, fun w => ?_⟩
  linear_combination hd

lemma norm_quadratic_root_lt {A B w : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hA : ‖A‖ < ε ^ 2 / 2) (hB : ‖B‖ < ε / 2)
    (hw : w ^ 2 + B * w + A = 0) : ‖w‖ < ε := by
  by_contra hh
  have hge : ε ≤ ‖w‖ := le_of_not_gt hh
  have hp : 0 < ‖w‖ := hε.trans_le hge
  have he : w ^ 2 = -(B * w + A) := by linear_combination hw
  have hnorm : ‖w‖ ^ 2 ≤ ‖B‖ * ‖w‖ + ‖A‖ := by
    calc
      ‖w‖ ^ 2 = ‖w ^ 2‖ := (norm_pow _ _).symm
      _ = ‖B * w + A‖ := by rw [he, norm_neg]
      _ ≤ ‖B * w‖ + ‖A‖ := norm_add_le _ _
      _ = ‖B‖ * ‖w‖ + ‖A‖ := by rw [norm_mul]
  have hbw := mul_lt_mul_of_pos_right hB hp
  have hew := mul_le_mul_of_nonneg_left hge hε.le
  have hww := mul_le_mul_of_nonneg_right hge hp.le
  nlinarith

end Submission.Obl.transit_gate_root_pair
