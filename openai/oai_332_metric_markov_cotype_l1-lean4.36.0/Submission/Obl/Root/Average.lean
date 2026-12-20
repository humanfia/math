import Submission.Obl.Root.Flat

set_option autoImplicit false

namespace Submission.Obl.Root

open Finset

variable {B J : Type*} [Fintype B] [Fintype J]

/-- The conditional-expectation step of the paper's martingale estimate. -/
lemma flat_average {w : B → ℝ} (hw : ∀ b, 0 ≤ w b)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) (hasum : ∑ j, a j = 1)
    (u : B → ℝ) (v : J → B → ℝ) (e : B → ℝ)
    (hu : ∀ b, u b ∈ Set.Icc 0 1) (hv : ∀ j b, v j b ∈ Set.Icc 0 1)
    (he : ∀ b, e b = 0 ∨ e b = 1) (hmean : ∀ b, ∑ j, a j * v j b = u b) :
    (∑ j, a j * wnorm w (fun b => cubic (v j b)-cubic (u b)) ^ 2) ≤
      108 * ((∑ j, a j * potential w e (v j))-potential w e u) := by
  have hlin : ∑ j, a j * pairing w (u-e) (v j-u) = 0 := by
    simp only [pairing, Pi.sub_apply, mul_sum]
    rw [sum_comm]
    have hzero : ∀ b, ∑ j, a j * (w b * (u b-e b) * (v j b-u b)) = 0 := by
      intro b
      calc
        _ = w b * (u b-e b) * ((∑ j, a j*v j b)-(∑ j, a j)*u b) := by
          simp only [mul_sum, sum_mul, ← sum_sub_distrib]
          apply sum_congr rfl
          intro j _
          ring
        _ = 0 := by rw [hmean, hasum]; ring
    simp_rw [hzero]
    simp
  have h := sum_le_sum fun j (_ : j ∈ (univ : Finset J)) =>
    mul_le_mul_of_nonneg_left (flat_estimate hw u (v j) e hu (hv j) he) (ha j)
  calc
    _ ≤ ∑ j, a j * (108*(potential w e (v j)-potential w e u-
        4*quadratic w (u-e)*pairing w (u-e) (v j-u))) := h
    _ = 108*((∑ j, a j*potential w e (v j))-potential w e u) := by
      have heq : (∑ j, a j * (108*(potential w e (v j)-potential w e u-
          4*quadratic w (u-e)*pairing w (u-e) (v j-u)))) =
          108*((∑ j, a j*potential w e (v j))-(∑ j, a j)*potential w e u-
            4*quadratic w (u-e)*(∑ j, a j*pairing w (u-e) (v j-u))) := by
        simp only [mul_sum, sum_mul, ← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        ring
      rw [heq, hasum, hlin]
      ring

end Submission.Obl.Root
