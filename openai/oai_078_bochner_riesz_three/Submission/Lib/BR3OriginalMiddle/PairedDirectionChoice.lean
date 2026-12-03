/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/PairedDirectionChoice.lean,
branch x0145 through eba1ea21. Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.StripParameterGeometry

namespace Submission.Lib.BR3OriginalMiddle

/-- A separated bounded parameter pair has a literal unit chord
direction, with the original separation as a lower bound on its
length. These are the geometric inputs of the paired point core. -/
theorem exists_unit_parameter_chord {dc dr a : ℝ}
    (hc : |dc| ≤ 1 / 2) (hr : |dr| ≤ 1 / 2) (ha : 0 < a)
    (hsep : a ≤ max |dc| |dr|) :
    ∃ α u v : ℝ, a ≤ α ∧ 0 < α ∧ α ≤ 1 ∧ u ^ 2 + v ^ 2 = 1 ∧
      dc = α * u ∧ dr = α * v := by
  let α := Real.sqrt (dc ^ 2 + dr ^ 2)
  have hnonneg : 0 ≤ α := Real.sqrt_nonneg _
  have hsq : α ^ 2 = dc ^ 2 + dr ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hcα : |dc| ≤ α := by nlinarith [sq_abs dc, sq_nonneg dr, abs_nonneg dc]
  have hrα : |dr| ≤ α := by nlinarith [sq_abs dr, sq_nonneg dc, abs_nonneg dr]
  have haα : a ≤ α := hsep.trans (max_le hcα hrα)
  have hα : 0 < α := ha.trans_le haα
  have hc2 : dc ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg dc) hc 2
  have hr2 : dr ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg dr) hr 2
  have hα1 : α ≤ 1 := by nlinarith only [hsq, hc2, hr2]
  refine ⟨α, dc / α, dr / α, haα, hα, hα1, ?_, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div]
    exact (div_eq_iff (pow_ne_zero 2 hα.ne')).mpr (by simpa only [one_mul] using hsq.symm)
  · field_simp
  · field_simp

/-- Applying a unit chord decomposition to the exact tied shear gives
the two parallel-label identities used by the finite coordinate code. -/
theorem shear_middle_parallel {dc dr α u v X Y W : ℝ}
    (hc : dc = α * u) (hr : dr = α * v) :
    Y + dc * X = Y + α * u * X ∧ W + dr * X = W + α * v * X := by
  rw [hc, hr]
  exact ⟨rfl, rfl⟩

end Submission.Lib.BR3OriginalMiddle
