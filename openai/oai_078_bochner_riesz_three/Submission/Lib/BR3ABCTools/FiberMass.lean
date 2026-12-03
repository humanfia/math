/- Adapted from: here:o088
Original-mass whole-fiber buffering, by x0331. -/
import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- Sum original fiber masses by the multiplicity of each original point. -/
theorem sum_fiber_mass_eq {I X : Type*} [DecidableEq X]
    (J : Finset I) (V : I → Finset X) (μ : X → ℝ) :
    (∑ j ∈ J, ∑ x ∈ V j, μ x) =
      ∑ x ∈ J.biUnion V, μ x * ((J.filter (fun j => x ∈ V j)).card : ℝ) := by
  classical
  let F := J.biUnion V
  have hfilter (j : I) (hj : j ∈ J) : F.filter (fun x => x ∈ V j) = V j := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_filter.mp hx).2
    · intro hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, hj, hx⟩, hx⟩
  calc
    _ = ∑ j ∈ J, ∑ x ∈ F, if x ∈ V j then μ x else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_filter, hfilter j hj]
    _ = ∑ x ∈ F, ∑ j ∈ J, if x ∈ V j then μ x else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.sum_filter]
      simp [mul_comm]

theorem union_mass_le_sum_fiber_mass {I X : Type*} [DecidableEq X]
    (J : Finset I) (V : I → Finset X) (μ : X → ℝ)
    (hμ : ∀ x ∈ J.biUnion V, 0 ≤ μ x) :
    (∑ x ∈ J.biUnion V, μ x) ≤ ∑ j ∈ J, ∑ x ∈ V j, μ x := by
  classical
  rw [sum_fiber_mass_eq]
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨j, hj, hxV⟩ := Finset.mem_biUnion.mp hx
  have hcard : (1 : ℝ) ≤ (J.filter (fun j => x ∈ V j)).card := by
    exact_mod_cast (Finset.one_le_card.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hxV⟩⟩)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hcard
    (hμ x (Finset.mem_biUnion.mpr ⟨j, hj, hxV⟩))

theorem sum_fiber_mass_le_of_multiplicity {I X : Type*} [DecidableEq X]
    (J : Finset I) (V : I → Finset X) (μ : X → ℝ) {K : ℝ}
    (hμ : ∀ x ∈ J.biUnion V, 0 ≤ μ x)
    (hmult : ∀ x ∈ J.biUnion V, ((J.filter (fun j => x ∈ V j)).card : ℝ) ≤ K) :
    (∑ j ∈ J, ∑ x ∈ V j, μ x) ≤ K * (∑ x ∈ J.biUnion V, μ x) := by
  rw [sum_fiber_mass_eq]
  calc
    _ ≤ ∑ x ∈ J.biUnion V, μ x * K := Finset.sum_le_sum
      (fun x hx => mul_le_mul_of_nonneg_left (hmult x hx) (hμ x hx))
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

end Submission.Lib.BR3ABCTools
