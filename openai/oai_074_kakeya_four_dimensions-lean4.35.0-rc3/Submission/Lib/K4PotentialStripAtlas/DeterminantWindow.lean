/- Adapted from: here:o267
   Session x0945, exact common-factor determinant window proof.
   Source Submission/Obl/k4_original_potential_reference_completion/DeterminantWindow.lean. -/
import Mathlib

namespace Submission.Lib.K4PotentialStripAtlas.DeterminantWindow

noncomputable section

/-- An EXACT common multiplicative determinant loss has a common real gain. -/
def gain (N factor : ℝ) : ℝ := -Real.logb N factor

theorem factor_eq_power {N factor : ℝ} (hN : 1 < N) (hf : 0 < factor) :
    factor = N ^ (-gain N factor) := by
  dsimp only [gain]
  rw [neg_neg, Real.rpow_logb (zero_lt_one.trans hN) (ne_of_gt hN) hf]

theorem gain_bounds {N factor lo hi : ℝ} (hN : 1 < N) (hf : 0 < factor)
    (hlow : N ^ (-hi) ≤ factor) (hhigh : factor ≤ N ^ (-lo)) :
    lo ≤ gain N factor ∧ gain N factor ≤ hi := by
  have h1 := (Real.logb_le_logb hN (Real.rpow_pos_of_pos (zero_lt_one.trans hN) _) hf).mpr hlow
  have h2 := (Real.logb_le_logb hN hf (Real.rpow_pos_of_pos (zero_lt_one.trans hN) _)).mpr hhigh
  rw [Real.logb_rpow (zero_lt_one.trans hN) (ne_of_gt hN)] at h1 h2
  dsimp only [gain]
  constructor <;> linarith

/-- Multiplying every chart by the SAME exact determinant factor preserves
the original window width alpha; the saving is not charged to alpha. -/
theorem multiply_window {N factor v w alpha : ℝ} (hN : 1 < N) (hf : 0 < factor)
    (hlo : N ^ (-(w + alpha)) ≤ v) (hhi : v ≤ N ^ (-w)) :
    N ^ (-(w + gain N factor + alpha)) ≤ v * factor ∧
      v * factor ≤ N ^ (-(w + gain N factor)) := by
  have he (a : ℝ) : N ^ (-(a + gain N factor)) = N ^ (-a) * factor := by
    rw [neg_add, Real.rpow_add (zero_lt_one.trans hN), ← factor_eq_power hN hf]
  constructor
  · rw [show w + gain N factor + alpha = (w + alpha) + gain N factor by ring, he]
    exact mul_le_mul_of_nonneg_right hlo hf.le
  · rw [he]
    exact mul_le_mul_of_nonneg_right hhi hf.le

/-- The potential atlas retains one common beta and its original alpha
window after a uniform strip determinant multiplier. -/
theorem multiply_atlas_window {N factor v nw beta L alpha : ℝ}
    (hN : 1 < N) (hL : L ≠ 0) (hf : 0 < factor)
    (hlo : N ^ (-(nw + beta * L + alpha)) ≤ v) (hhi : v ≤ N ^ (-(nw + beta * L))) :
    N ^ (-(nw + (beta + gain N factor / L) * L + alpha)) ≤ v * factor ∧
      v * factor ≤ N ^ (-(nw + (beta + gain N factor / L) * L)) := by
  have he : nw + (beta + gain N factor / L) * L = nw + beta * L + gain N factor := by
    field_simp
    ring
  rw [he]
  exact multiply_window hN hf hlo hhi

end

end Submission.Lib.K4PotentialStripAtlas.DeterminantWindow
