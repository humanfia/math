import Submission.Obl.k4_profile_adapted_degree_reduction.Defs
import Submission.Obl.k4_clean_cover_graph_atlas.CleanCaps

namespace Submission.Obl.k4_profile_adapted_degree_reduction

/-- One factor of two in the slack absorbs the original fitting error, leaving
half the new tolerance for the actual quadratic truncation error. -/
theorem fit_budget_of_half_tail {N α α' r e e' z tail : ℝ}
    (hN : 1 ≤ N) (hz : 0 ≤ z) (he : e' ≤ e)
    (hfactor : 2 * N ^ α ≤ N ^ α')
    (htail : 2 * tail ≤ N ^ α' * δ N (r + e' * z)) :
    N ^ α * δ N (r + e * z) + tail ≤ N ^ α' * δ N (r + e' * z) := by
  have hδ : δ N (r + e * z) ≤ δ N (r + e' * z) :=
    Submission.Obl.k4_clean_cover_graph_atlas.delta_antitone hN
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right he hz))
  have hδ0 : 0 ≤ δ N (r + e' * z) := by dsimp only [δ]; positivity
  have he0 := mul_le_mul_of_nonneg_left hδ
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) α).le
  have he1 := mul_le_mul_of_nonneg_right hfactor hδ0
  nlinarith

/-- A positive exponent gap gives the factor-two slack budget. -/
theorem two_mul_rpow_le {N α α' : ℝ} (hN : 0 < N)
    (hgap : 2 ≤ N ^ (α' - α)) : 2 * N ^ α ≤ N ^ α' := by
  have h := mul_le_mul_of_nonneg_left hgap (Real.rpow_pos_of_pos hN α).le
  have he : N ^ α * N ^ (α' - α) = N ^ α' := by
    rw [← Real.rpow_add hN]
    congr 1
    ring
  rw [he] at h
  nlinarith

/-- The same factor-two budget pays a half-sized original mass floor. -/
theorem half_original_floor {N α α' κ : ℝ} (hN : 0 < N) (hκ : 0 ≤ κ)
    (hgap : 2 ≤ N ^ (α' - α)) :
    ENNReal.ofReal (N ^ (-α') * κ⁻¹ / 16) ≤
      ENNReal.ofReal (N ^ (-α) * κ⁻¹ / 32) := by
  have h : 2 * N ^ (-α') ≤ N ^ (-α) := by
    apply two_mul_rpow_le hN
    simpa only [neg_sub_neg] using hgap
  apply ENNReal.ofReal_le_ofReal
  have hh := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hκ)
  nlinarith

/-- Every later tolerance admits such a factor-two budget eventually along
an unbounded source sequence. -/
theorem eventually_two_mul_rpow_le {N : ℕ → ℝ} (hN : Filter.Tendsto N Filter.atTop Filter.atTop)
    {α α' : ℝ} (hα : α < α') :
    ∀ᶠ k in Filter.atTop, 2 * N k ^ α ≤ N k ^ α' := by
  have hp := (tendsto_rpow_atTop (sub_pos.mpr hα)).comp hN
  filter_upwards [hN.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
    hp.eventually (Filter.eventually_ge_atTop (2 : ℝ))] with k hk hkp
  exact two_mul_rpow_le (zero_lt_one.trans_le hk) hkp

end Submission.Obl.k4_profile_adapted_degree_reduction
