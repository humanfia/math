/- Adapted from: here:o088
Weighted density-scale bounds by x0331. -/
import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- A density zoom below the original Frostman exponent retains a useful radius.
Both the original input loss and the retained-density loss are charged. -/
theorem mesh_bound_of_weighted_density {δ R β β₀ η ε M : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hgap : β < β₀)
    (hlower : δ ^ ε * R ^ β ≤ M)
    (hupper : M ≤ δ ^ (-η) * R ^ β₀) :
    δ / R ≤ δ ^ (1 - (η + ε) / (β₀ - β)) := by
  have hp : 0 < β₀ - β := sub_pos.mpr hgap
  have hlog := Real.log_le_log
    (mul_pos (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hR _))
    (hlower.trans hupper)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hδ,
    Real.log_rpow hR, Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hδ, Real.log_rpow hR] at hlog
  apply (Real.log_le_log_iff (div_pos hδ hR) (Real.rpow_pos_of_pos hδ _)).mp
  rw [Real.log_div hδ.ne' hR.ne', Real.log_rpow hδ]
  apply (mul_le_mul_iff_of_pos_right hp).mp
  field_simp [hp.ne']
  nlinarith only [hlog]

/-- Apply the strict-gap radius bound to an actual retained tagged population
inside an original interval. Tags may repeat their positions. -/
theorem mesh_bound_of_weighted_interval_retention {I : Type*}
    (B S : Finset I) (ν v : I → ℝ) {δ R z β β₀ η ε : ℝ}
    (hδ : 0 < δ) (hδR : δ ≤ R) (hR1 : R ≤ 1) (hgap : β < β₀)
    (hν : ∀ j ∈ B, 0 ≤ ν j) (hSB : S ⊆ B)
    (hball : ∀ j ∈ S, |v j - z| ≤ R)
    (hNC : ∀ z R : ℝ, δ ≤ R → R ≤ 1 →
      (∑ j ∈ B.filter (fun j => |v j - z| ≤ R), ν j) ≤ δ ^ (-η) * R ^ β₀)
    (hretain : δ ^ ε * R ^ β ≤ ∑ j ∈ S, ν j) :
    δ / R ≤ δ ^ (1 - (η + ε) / (β₀ - β)) := by
  classical
  apply mesh_bound_of_weighted_density hδ (hδ.trans_le hδR) hgap hretain
  have hsub : S ⊆ B.filter (fun j => |v j - z| ≤ R) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨hSB hj, hball j hj⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j hj _ => hν j (Finset.mem_filter.mp hj).1)).trans (hNC z R hδR hR1)

end Submission.Lib.BR3ABCTools
