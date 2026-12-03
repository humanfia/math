import Submission.Obl.br3_rw_degree_controlled_collision_localization.Interfaces

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

theorem cancel_rpow_bound {x a p C : ℝ} (ha : 0 < a)
    (h : x * a ^ p ≤ C) : x ≤ C * a ^ (-p) := by
  rw [Real.rpow_neg ha.le]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos ha p)).mpr
  simpa only [div_eq_mul_inv] using h

theorem inverse_rpow_product (a p : ℝ) (ha : 0 < a) : a ^ p * a ^ (-p) = 1 := by
  rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]

theorem rpow_combine (a p q : ℝ) (ha : 0 < a) : a ^ p * a ^ q = a ^ (p + q) :=
  (Real.rpow_add ha p q).symm

end Submission.Obl.br3_rw_degree_controlled_collision_localization
