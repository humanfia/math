import Mathlib

/-! # Filling even rotations of a frame on a disk

Conjugation by a quaternion with coordinates `(w.re, w.im, t, 0)` gives a
three-dimensional frame. Along `t = 0` it fixes the first direction and rotates
the other two by the argument of `w²`. Keeping the length of the transverse
columns gives a filling for an arbitrary nonzero complex amplitude.
-/

noncomputable section

namespace Submission.Lib.RegularPlaneDisk
abbrev Pair := Matrix (Fin 3) (Fin 2) ℝ
abbrev Triple := Matrix (Fin 3) (Fin 3) ℝ

/-- Fix the first coordinate and multiply the last two coordinates by `z`.
This is the axial matrix used in o032's CompletePlane.rotation. -/
def axialMatrix (z : ℂ) : Triple := !![1, 0, 0; 0, z.re, -z.im; 0, z.im, z.re]

namespace RotationFill

open Matrix

theorem rotation_mul (z w : ℂ) : axialMatrix (z * w) = axialMatrix z * axialMatrix w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axialMatrix, Matrix.mul_apply, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im] <;> ring

theorem rotation_isUnit {z : ℂ} (hz : z ≠ 0) : IsUnit (axialMatrix z) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simpa [axialMatrix, det_fin_three, Complex.normSq_apply, mul_comm]
    using (ne_of_gt (Complex.normSq_pos.mpr hz))

theorem continuous_rotation : Continuous axialMatrix := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp [axialMatrix] <;> fun_prop

/-- The matrix of quaternionic conjugation, with first column divided by the
squared quaternion norm so that its boundary value fixes the first basis vector. -/
def spinMatrix (w : ℂ) (t : ℝ) : Triple :=
  let u := w.re
  let v := w.im
  let d := u ^ 2 + v ^ 2 + t ^ 2
  !![(u^2 + v^2 - t^2) / d, 2*v*t, 2*u*t;
      2*v*t / d, u^2 - v^2 + t^2, -2*u*v;
      -2*u*t / d, 2*u*v, u^2 - v^2 - t^2]

private theorem denom_ne {w : ℂ} {t : ℝ} (h : w ≠ 0 ∨ t ≠ 0) :
    w.re ^ 2 + w.im ^ 2 + t ^ 2 ≠ 0 := by
  intro he
  rcases h with h | h
  · apply h
    apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;> nlinarith [sq_nonneg w.re, sq_nonneg w.im, sq_nonneg t]
  · apply h
    nlinarith [sq_nonneg w.re, sq_nonneg w.im, sq_nonneg t]

theorem spinMatrix_isUnit {w : ℂ} {t : ℝ} (h : w ≠ 0 ∨ t ≠ 0) : IsUnit (spinMatrix w t) := by
  have hd := denom_ne h
  have he : (spinMatrix w t).det = (w.re ^ 2 + w.im ^ 2 + t ^ 2) ^ 2 := by
    simp [spinMatrix, det_fin_three]
    field_simp
    ring
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, he]
  exact pow_ne_zero _ hd

theorem spinMatrix_zero {w : ℂ} (hw : w ≠ 0) : spinMatrix w 0 = axialMatrix (w ^ 2) := by
  have hd : w.re ^ 2 + w.im ^ 2 ≠ 0 := by simpa using denom_ne (t := 0) (Or.inl hw)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinMatrix, axialMatrix, pow_two, Complex.mul_re, Complex.mul_im,
      show w.re*w.re + w.im*w.im ≠ 0 by simpa [pow_two] using hd] <;> ring

set_option maxHeartbeats 1200000 in
theorem continuousAt_spinMatrix {w : ℂ} {t : ℝ} (h : w ≠ 0 ∨ t ≠ 0) :
    ContinuousAt (fun p : ℂ × ℝ => spinMatrix p.1 p.2) (w,t) := by
  have hd := denom_ne h
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> dsimp [spinMatrix] <;> fun_prop (disch := assumption)

/-- A complex square on the boundary of a disk extends there as an invertible
three-by-three matrix, even when the square root vanishes in the interior. -/
theorem fill_square {R : ℝ} {w : ℂ → ℂ} (hw : Continuous w)
    (hn : ∀ z, R ≤ ‖z‖ → w z ≠ 0) :
    ∃ B : ℂ → Triple, Continuous B ∧ (∀ z, IsUnit (B z)) ∧
      ∀ z, R ≤ ‖z‖ → B z = axialMatrix (w z ^ 2) := by
  let t (z : ℂ) := max (R - ‖z‖) 0
  have ht : Continuous t := by dsimp [t]; fun_prop
  have h (z : ℂ) : w z ≠ 0 ∨ t z ≠ 0 := by
    by_cases hz : R ≤ ‖z‖
    · exact Or.inl (hn z hz)
    · exact Or.inr (ne_of_gt (lt_max_of_lt_left (sub_pos.mpr (lt_of_not_ge hz))))
  refine ⟨fun z => spinMatrix (w z) (t z), continuous_iff_continuousAt.mpr (fun z =>
    (continuousAt_spinMatrix (h z)).comp (f := fun x => (w x, t x)) (x := z) (hw.prodMk ht).continuousAt), fun z => spinMatrix_isUnit (h z), ?_⟩
  intro z hz
  simpa [t, max_eq_right (sub_nonpos.mpr hz)] using spinMatrix_zero (hn z hz)

end RotationFill
end Submission.Lib.RegularPlaneDisk
