-- Adapted from this LOT tree o173/x0598, commit b7284666,
-- Submission/Obl/k4_quadratic_cover_to_analytical_atlas/RepresentativeScale.lean (namespace renamed).

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Submission.Obl.k4_clean_cover_graph_atlas

/-- The lower scale retained by representative selection gives an explicit
inverse-scale bound, even when the affine derivative is selected. -/
theorem representative_scale_inv_le {s sq η : ℝ} (hs : 0 < s) (hη : 0 ≤ η)
    (hlower : s / (1 + 80 * η) ≤ sq) : 0 < sq ∧ sq⁻¹ ≤ (1 + 80 * η) / s := by
  have hden : 0 < 1 + 80 * η := by positivity
  have hsq : 0 < sq := (div_pos hs hden).trans_le hlower
  refine ⟨hsq, ?_⟩
  apply (le_div_iff₀ hs).mpr
  have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hden).mp hlower) (inv_nonneg.mpr hsq.le)
  simpa only [← mul_assoc, inv_mul_cancel₀ hsq.ne', one_mul] using hh

/-- Polynomial source bounds for the initial inverse scale and matching error
remain polynomial after selecting the bin representative's test. -/
theorem representative_scale_power_bound {N s sq η : ℝ} (hN : 2 ≤ N) (hs : 0 < s)
    (hη : 0 ≤ η) (p q : ℕ) (hsinv : s⁻¹ ≤ N ^ p) (hηbound : η ≤ N ^ q)
    (hlower : s / (1 + 80 * η) ≤ sq) : sq⁻¹ ≤ N ^ (p + q + 7) := by
  have hNpos : 0 < N := by linarith
  have hNq : 1 ≤ N ^ q := one_le_pow₀ (by linarith : 1 ≤ N)
  have hN7 : (81 : ℝ) ≤ N ^ 7 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hN 7
    norm_num at hh
    linarith
  have hbound : 1 + 80 * η ≤ 81 * N ^ q := by nlinarith
  calc
    _ ≤ (1 + 80 * η) * s⁻¹ := by
      simpa only [div_eq_mul_inv] using (representative_scale_inv_le hs hη hlower).2
    _ ≤ (81 * N ^ q) * N ^ p := mul_le_mul hbound hsinv (inv_nonneg.mpr hs.le) (by positivity)
    _ = 81 * N ^ (p + q) := by simp only [pow_add]; ring
    _ ≤ N ^ 7 * N ^ (p + q) := mul_le_mul_of_nonneg_right hN7 (pow_nonneg hNpos.le _)
    _ = _ := by simp only [pow_add]; ring

end Submission.Obl.k4_clean_cover_graph_atlas
