-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/CountError.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.FullProfileCount
import Submission.Lib.BR3Transport

namespace Submission.Obl.br3_ren_wang.WeightedChart

/-- All exact density and fixed chart losses in the full original tube
count are absorbed into a prescribed original logarithmic error. No grid,
source, tube probability or profile appears in this cutoff. -/
theorem exists_full_profile_count_error
    {εH εP εF εbin a θ ε : ℝ}
    (ha : 0 ≤ a) (hεF : 0 ≤ εF) (hθ : 0 < θ)
    (hbudget : εH + εP + εbin + 3 * a + εF < ε) :
    ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧ ∀ ρ σ : ℝ,
      0 < ρ → ρ < D → 0 < σ → ρ / 4 ≤ σ →
      (εH + εP + εbin) * Real.log (1 / ρ) + a * Real.log (1 / σ) +
        εF * Real.log (1 / (8 * σ)) + Real.log 2 + Real.log 16 +
        2 * Real.log (σ ^ (-a) / θ) ≤ ε * Real.log (1 / ρ) := by
  let C := (3 * a + εF) * Real.log 4 + Real.log 2 + Real.log 16 - 2 * Real.log θ
  obtain ⟨D, hD, hconstant⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := C) (sub_pos.mpr hbudget)
  refine ⟨min D 1, lt_min hD zero_lt_one, min_le_right _ _, ?_⟩
  intro ρ σ hρ hρD hσ hlow
  have hρ1 : ρ < 1 := hρD.trans_le (min_le_right _ _)
  have hL : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hconst : C ≤ (ε - (εH + εP + εbin + 3 * a + εF)) * Real.log (1 / ρ) :=
    ((div_lt_iff₀ hL).mp (hconstant ρ hρ hρD)).le
  have hlogK : Real.log (σ ^ (-a) / θ) = a * Real.log (1 / σ) - Real.log θ := by
    rw [Real.log_div (Real.rpow_pos_of_pos hσ _).ne' hθ.ne', Real.log_rpow hσ]
    simp only [one_div, Real.log_inv]
    ring
  have hlogs : Real.log (1 / σ) ≤ Real.log (1 / ρ) + Real.log 4 := by
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < ρ / 4) hlow
    rw [Real.log_div hρ.ne' (by norm_num : (4 : ℝ) ≠ 0)] at hh
    simp only [one_div, Real.log_inv]
    linarith only [hh]
  have hlogδ : Real.log (1 / (8 * σ)) ≤ Real.log (1 / σ) := by
    have hh : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    simp only [one_div, Real.log_inv, Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hσ.ne']
    linarith only [hh]
  have hlogprice := mul_le_mul_of_nonneg_left hlogs (show 0 ≤ 3 * a + εF by positivity)
  have hδprice := mul_le_mul_of_nonneg_left hlogδ hεF
  rw [hlogK]
  dsimp only [C] at hconst
  nlinarith only [hconst, hlogprice, hδprice]

end Submission.Obl.br3_ren_wang.WeightedChart
