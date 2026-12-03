import Mathlib

/-! Adapted from this LOT tree, obligation o245, session x0852,
branch x0852 at d50c59d5b1367f287a76eef33f4c400a8e312ee2,
file `Submission/Obl/k4_horizontal_interior_parameter_bootstrap/ConditionalCaps.lean`.
The namespace and internal imports are changed to o272. -/

namespace Submission.Obl.k4_horizontal_strict_parameter_step

open MeasureTheory Set

/-- An absolute spatial cap becomes a relative cap under the unchanged original
prior once an active coefficient bin has its earlier prior floor. Inactive bins
cost zero. The floor need only be stored before later label restrictions. -/
theorem relative_cap_of_prior_floor {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (S C : Set α) {q r p B τ : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hB : 0 ≤ B) (hτ : 0 < τ)
    (hcap : ν S ≤ ENNReal.ofReal (B * q ^ p))
    (hfloor : S.Nonempty → ENNReal.ofReal (τ * r ^ p) ≤ ν C) :
    ν S ≤ ENNReal.ofReal (B / τ * (q / r) ^ p) * ν C := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, measure_empty]
    exact zero_le
  have hid : (B / τ * (q / r) ^ p) * (τ * r ^ p) = B * q ^ p := by
    rw [Real.div_rpow hq.le hr.le]
    field_simp [hτ.ne', (Real.rpow_pos_of_pos hr p).ne']
  calc
    _ ≤ ENNReal.ofReal (B * q ^ p) := hcap
    _ = ENNReal.ofReal (B / τ * (q / r) ^ p) * ENNReal.ofReal (τ * r ^ p) := by
      rw [← ENNReal.ofReal_mul (by positivity), hid]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hfloor hS) zero_le

end Submission.Obl.k4_horizontal_strict_parameter_step
