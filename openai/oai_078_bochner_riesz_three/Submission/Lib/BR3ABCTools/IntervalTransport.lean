/- Adapted from: here:o088
 Original finite weighted ABC helpers by x0331. -/
import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- Moving tagged coordinates by at most `r` transports interval
nonconcentration down to the new mesh `r/2`, with a fixed factor three. -/
theorem interval_nc_of_approximation {I : Type*}
    (B : Finset I) (ν v v' : I → ℝ) {r L b : ℝ}
    (hr : 0 < r) (hL : 1 ≤ L) (hb : 0 ≤ b)
    (hν : ∀ j ∈ B, 0 ≤ ν j) (hprob : (∑ j ∈ B, ν j) ≤ 1)
    (hclose : ∀ j ∈ B, |v j - v' j| ≤ r)
    (hNC : ∀ z R : ℝ, r ≤ R → R ≤ 1 →
      (∑ j ∈ B.filter (fun j => |v j - z| ≤ R), ν j) ≤ L * R ^ b)
    {z R : ℝ} (hR : r / 2 ≤ R) (hR1 : R ≤ 1) :
    (∑ j ∈ B.filter (fun j => |v' j - z| ≤ R), ν j) ≤
      (L * (3 : ℝ) ^ b) * R ^ b := by
  classical
  have hRp : 0 < R := by linarith
  have hsplit : L * (3 * R) ^ b = (L * (3 : ℝ) ^ b) * R ^ b := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hRp.le]
    ring
  rw [← hsplit]
  by_cases hsmall : 3 * R ≤ 1
  · have hsub : B.filter (fun j => |v' j - z| ≤ R) ⊆
        B.filter (fun j => |v j - z| ≤ 3 * R) := by
      intro j hj
      obtain ⟨hjB, hjR⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨hjB, ?_⟩
      calc
        |v j - z| = |(v j - v' j) + (v' j - z)| := by congr 1 <;> ring
        _ ≤ |v j - v' j| + |v' j - z| := abs_add_le _ _
        _ ≤ 3 * R := by linarith [hclose j hjB]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j hj _ => hν j (Finset.mem_filter.mp hj).1)).trans
        (hNC z (3 * R) (by linarith) hsmall)
  · have hm : (∑ j ∈ B.filter (fun j => |v' j - z| ≤ R), ν j) ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j hj _ => hν j hj)).trans hprob
    have hp : 1 ≤ (3 * R) ^ b := Real.one_le_rpow (by linarith) hb
    exact hm.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hp)])

/-- Reflection preserves original weighted interval bounds exactly. -/
theorem interval_nc_reflection {I : Type*}
    (B : Finset I) (ν v : I → ℝ) {δ L b : ℝ}
    (hNC : ∀ z R : ℝ, δ ≤ R → R ≤ 1 →
      (∑ j ∈ B.filter (fun j => |v j - z| ≤ R), ν j) ≤ L * R ^ b)
    {z R : ℝ} (hR : δ ≤ R) (hR1 : R ≤ 1) :
    (∑ j ∈ B.filter (fun j => |(1 - v j) - z| ≤ R), ν j) ≤ L * R ^ b := by
  have heq : B.filter (fun j => |(1 - v j) - z| ≤ R) =
      B.filter (fun j => |v j - (1 - z)| ≤ R) := by
    congr 1
    funext j
    have hh : (1 - v j) - z = -(v j - (1 - z)) := by ring
    simp only [hh, abs_neg]
  rw [heq]
  exact hNC (1 - z) R hR hR1

/-- Conditional angular nonconcentration between `r*r` and `r` becomes
nonconcentration of the signed affine slope coordinate down to `r/2`. -/
theorem interval_nc_of_angular_rescaling {I : Type*}
    (C : Finset I) (ω w : I → ℝ) {r L g w₀ : ℝ}
    (hr : 0 < r) (hL : 1 ≤ L) (hg : 0 ≤ g)
    (hω : ∀ k ∈ C, 0 ≤ ω k) (hprob : (∑ k ∈ C, ω k) ≤ 1)
    (hNC : ∀ z R : ℝ, r * r ≤ R → R ≤ r →
      (∑ k ∈ C.filter (fun k => |w k - z| ≤ R), ω k) ≤ L * (R / r) ^ g)
    {z R : ℝ} (hR : r / 2 ≤ R) (hR1 : R ≤ 1) :
    (∑ k ∈ C.filter (fun k => |(w₀ - w k) / (2 * r) - z| ≤ R), ω k) ≤
      (L * (2 : ℝ) ^ g) * R ^ g := by
  classical
  have hRp : 0 < R := by linarith
  have hsplit : L * (2 * R) ^ g = (L * (2 : ℝ) ^ g) * R ^ g := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hRp.le]
    ring
  rw [← hsplit]
  by_cases hsmall : R ≤ 1 / 2
  · have hsub : C.filter (fun k => |(w₀ - w k) / (2 * r) - z| ≤ R) ⊆
        C.filter (fun k => |w k - (w₀ - 2 * r * z)| ≤ 2 * r * R) := by
      intro k hk
      obtain ⟨hkC, hkR⟩ := Finset.mem_filter.mp hk
      refine Finset.mem_filter.mpr ⟨hkC, ?_⟩
      have heq : (w₀ - w k) / (2 * r) - z =
          -(w k - (w₀ - 2 * r * z)) / (2 * r) := by field_simp; ring
      rw [heq, abs_div, abs_neg, abs_of_pos (show 0 < 2 * r by positivity)] at hkR
      have hh := (div_le_iff₀ (show 0 < 2 * r by positivity)).mp hkR
      nlinarith only [hh]
    have hm := (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k hk _ => hω k (Finset.mem_filter.mp hk).1)).trans
        (hNC (w₀ - 2 * r * z) (2 * r * R)
          (by nlinarith) (by nlinarith))
    have hscale : 2 * r * R / r = 2 * R := by field_simp
    simpa only [hscale] using hm
  · have hm : (∑ k ∈ C.filter (fun k => |(w₀ - w k) / (2 * r) - z| ≤ R), ω k) ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun k hk _ => hω k hk)).trans hprob
    have hp : 1 ≤ (2 * R) ^ g := Real.one_le_rpow (by linarith) hg
    exact hm.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hp)])

end Submission.Lib.BR3ABCTools
