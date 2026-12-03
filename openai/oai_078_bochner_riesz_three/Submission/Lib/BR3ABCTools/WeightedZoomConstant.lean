/- Adapted from: here:o088
Original weighted projection and density tools by x0331. -/
import Submission.Lib.BR3ABCTools.WeightedDensityZoom

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- The weighted density scale bound with an explicit fixed Frostman constant. -/
theorem mesh_bound_of_weighted_density_with_constant {δ R K β β₀ η ε M : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hK : 0 < K) (hgap : β < β₀)
    (hlower : δ ^ ε * R ^ β ≤ M)
    (hupper : M ≤ K * δ ^ (-η) * R ^ β₀) :
    δ / R ≤ K ^ (1 / (β₀ - β)) * δ ^ (1 - (η + ε) / (β₀ - β)) := by
  have hp : 0 < β₀ - β := sub_pos.mpr hgap
  have hlog := Real.log_le_log
    (mul_pos (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hR _))
    (hlower.trans hupper)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hδ,
    Real.log_rpow hR, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hδ,
    Real.log_rpow hR] at hlog
  apply (Real.log_le_log_iff (div_pos hδ hR)
    (mul_pos (Real.rpow_pos_of_pos hK _) (Real.rpow_pos_of_pos hδ _))).mp
  rw [Real.log_div hδ.ne' hR.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hK, Real.log_rpow hδ]
  apply (mul_le_mul_iff_of_pos_right hp).mp
  field_simp [hp.ne']
  nlinarith only [hlog]

/-- Weighted density selection with its fixed original Frostman constant and
its actual radius retained in the conclusion. -/
theorem exists_weighted_density_zoom_with_constant {I : Type*}
    (B : Finset I) (ν v : I → ℝ) {δ K β β₀ η ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hK : 0 < K) (hβ : 0 ≤ β) (hgap : β < β₀)
    (hν : ∀ j ∈ B, 0 ≤ ν j) (hprob : δ ^ ε ≤ ∑ j ∈ B, ν j)
    (hv : ∀ j ∈ B, v j ∈ Set.Icc (0 : ℝ) 1)
    (hNC : ∀ z R : ℝ, δ ≤ R → R ≤ 1 →
      (∑ j ∈ B.filter (fun j => |v j - z| ≤ R), ν j) ≤
        K * δ ^ (-η) * R ^ β₀) :
    ∃ (A : Finset I) (a R : ℝ), A ⊆ B ∧ A.Nonempty ∧ δ ≤ R ∧ R ≤ 1 ∧
      0 < (∑ j ∈ A, ν j) ∧ δ ^ ε * R ^ β ≤ ∑ j ∈ A, ν j ∧
      δ / R ≤ K ^ (1 / (β₀ - β)) * δ ^ (1 - (η + ε) / (β₀ - β)) ∧
      (∀ j ∈ A, (v j - a) / R ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ j ∈ A, ν j / (∑ k ∈ A, ν k)) = 1 ∧
      (∀ z r : ℝ, δ / R ≤ r → r ≤ 1 →
        (∑ j ∈ A.filter (fun j => |(v j - a) / R - z| ≤ r),
          ν j / (∑ k ∈ A, ν k)) ≤ (2 : ℝ) ^ β * r ^ β) := by
  classical
  obtain ⟨A, a, R, hAB, hA, hδR, hR1, hmass, hretain, hunit, hsum, hzoom⟩ :=
    exists_weighted_density_zoom B ν v hδ hδ1 hβ hν
      ((Real.rpow_pos_of_pos hδ ε).trans_le hprob) hv
  have hR : 0 < R := hδ.trans_le hδR
  have hretain' : δ ^ ε * R ^ β ≤ ∑ j ∈ A, ν j :=
    (mul_le_mul_of_nonneg_right hprob (Real.rpow_nonneg hR.le β)).trans hretain
  have hball (j : I) (hj : j ∈ A) : |v j - a| ≤ R := by
    have hlo : 0 ≤ v j - a := by
      simpa only [zero_mul] using (le_div_iff₀ hR).mp (hunit j hj).1
    rw [abs_of_nonneg hlo]
    simpa only [one_mul] using (div_le_iff₀ hR).mp (hunit j hj).2
  have hsub : A ⊆ B.filter (fun j => |v j - a| ≤ R) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨hAB hj, hball j hj⟩
  have hupper := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j hj _ => hν j (Finset.mem_filter.mp hj).1)).trans (hNC a R hδR hR1)
  have hscale := mesh_bound_of_weighted_density_with_constant hδ hR hK hgap hretain' hupper
  exact ⟨A, a, R, hAB, hA, hδR, hR1, hmass, hretain', hscale, hunit, hsum, hzoom⟩

end Submission.Lib.BR3ABCTools
