import Submission.Obl.k4_profile_adapted_degree_reduction.TemplateNonflat

namespace Submission.Obl.k4_profile_adapted_degree_reduction

/-- Choose the working chart slack after all original exceptional powers,
angular scales and requested output tolerances have been fixed. -/
theorem exists_group_preparation_slack {g u τ c S : ℝ}
    (hg : 0 < g) (hu : 0 < u) (hτ : 0 < τ) (hc : 0 < c) (hS : 0 < S) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ 23*a < τ ∧ 2*a < g ∧ a ≤ u ∧
      60*a+2*(S*u/100) < S*u ∧ 20*a ≤ c ∧ a ≤ g/100 := by
  let a := min 1 (min (g/100) (min (u/100) (min (τ/100) (min (c/100) (S*u/1000)))))
  have ha : 0 < a := by dsimp only [a]; positivity
  have ha1 : a ≤ 1 := min_le_left _ _
  have hag : a ≤ g/100 := (min_le_right _ _).trans (min_le_left _ _)
  have hau : a ≤ u/100 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hat : a ≤ τ/100 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hac : a ≤ c/100 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have has : a ≤ S*u/1000 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  exact ⟨a, ha, ha1, by linarith, by linarith, by linarith,
    by nlinarith [mul_pos hS hu], by linarith, hag⟩

/-- The fixed original time precision pays the global plane-menu cost when
its determinant gain is chosen sufficiently small, before any source data. -/
theorem narrow_time_gain_budget (q : ℕ) {e κ₁ gain L : ℝ}
    (he : 0 < e) (hκ : 0 < κ₁) (hL : 0 < L)
    (hgain : gain ≤ e*κ₁/(100*(narrowPowerCost q : ℝ))) :
    (narrowPowerCost q : ℝ)*(gain*L) < e*κ₁*L/10 := by
  have hcost : 0 < (narrowPowerCost q : ℝ) := by unfold narrowPowerCost; positivity
  have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 100) hcost)).mp hgain
  have hc : (narrowPowerCost q : ℝ)*gain ≤ e*κ₁/100 := by nlinarith
  have hhL := mul_le_mul_of_nonneg_right hc hL.le
  nlinarith [mul_pos (mul_pos he hκ) hL]

end Submission.Obl.k4_profile_adapted_degree_reduction
