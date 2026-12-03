/- Adapted from: here:o088
 Original finite weighted ABC helpers by x0331. -/
import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- Expanding each strip slice to full original spatial cells counts each
original point once per strip that meets its cell. -/
theorem sum_cell_neighborhood_mass {X I B : Type*}
    [DecidableEq I] [DecidableEq B]
    (U P : Finset X) (μ : X → ℝ) (t : X → I) (c : X → B) :
    (∑ i ∈ P.image t, ∑ x ∈ U.filter
      (fun x => ∃ y ∈ P, t y = i ∧ c y = c x), μ x) =
    ∑ x ∈ U, μ x * (((P.filter (fun y => c y = c x)).image t).card : ℝ) := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have hlabels : (P.image t).filter
      (fun i => ∃ y ∈ P, t y = i ∧ c y = c x) =
      (P.filter (fun y => c y = c x)).image t := by
    ext i
    constructor
    · intro hi
      obtain ⟨y, hy, hti, hcy⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hcy⟩, hti⟩
    · intro hi
      obtain ⟨y, hy, hti⟩ := Finset.mem_image.mp hi
      obtain ⟨hyP, hcy⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨y, hyP, hti⟩, y, hyP, hti, hcy⟩
  rw [← Finset.sum_filter, hlabels]
  simp [mul_comm]

/-- Bounded strip multiplicity in each original cell bounds the total ambient
mass charged by all strip-local product extractions. -/
theorem sum_cell_neighborhood_mass_le {X I B : Type*}
    [DecidableEq I] [DecidableEq B]
    (U P : Finset X) (μ : X → ℝ) (t : X → I) (c : X → B)
    (hμ : ∀ x ∈ U, 0 ≤ μ x) {J : ℝ}
    (hvisit : ∀ x ∈ U,
      (((P.filter (fun y => c y = c x)).image t).card : ℝ) ≤ J) :
    (∑ i ∈ P.image t, ∑ x ∈ U.filter
      (fun x => ∃ y ∈ P, t y = i ∧ c y = c x), μ x) ≤
      J * (∑ x ∈ U, μ x) := by
  rw [sum_cell_neighborhood_mass]
  calc
    _ ≤ ∑ x ∈ U, μ x * J := Finset.sum_le_sum
      (fun x hx => mul_le_mul_of_nonneg_left (hvisit x hx) (hμ x hx))
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

end Submission.Lib.BR3ABCTools
