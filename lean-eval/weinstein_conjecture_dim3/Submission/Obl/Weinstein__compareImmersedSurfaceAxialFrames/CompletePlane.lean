import Submission.Lib.TangentCircle

/-! # Comparing two monomorphisms from a real plane

Complete the two columns by their cross product. Changing the basis of the plane multiplies
both completions by the same block matrix, so their quotient is independent of that basis.
-/

namespace Submission.Obl.Weinstein__compareImmersedSurfaceAxialFrames
namespace CompletePlane

open Matrix Submission.Lib.TangentCircle
noncomputable section

abbrev Pair := Matrix (Fin 3) (Fin 2) ℝ
abbrev Triple := Matrix (Fin 3) (Fin 3) ℝ

def complete (A : Pair) : Triple := (Matrix.of ![A.col 0, A.col 1, A.col 0 ⨯₃ A.col 1])ᵀ

theorem complete_unit (A : Pair) (h : Function.Injective A.mulVec) : IsUnit (complete A) := by
  have hi : LinearIndependent ℝ ![A.col 0, A.col 1] := by
    convert mulVec_injective_iff.mp h using 1
    ext i j
    fin_cases i <;> rfl
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, complete, det_transpose]
  let u := A.col 0
  let v := A.col 1
  let w := crossProduct u v
  change det ![u, v, w] ≠ 0
  rw [← triple_product_eq_det u v w, triple_product_permutation u v w, triple_product_permutation v w u,
    ne_eq, dotProduct_self_eq_zero]
  exact crossProduct_ne_zero_iff_linearIndependent.mpr hi

def basisChange (D : Matrix (Fin 2) (Fin 2) ℝ) : Triple :=
  !![D 0 0, D 0 1, 0; D 1 0, D 1 1, 0; 0, 0, D.det]

theorem basisChange_unit {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : IsUnit D) : IsUnit (basisChange D) := by
  have h : D.det ≠ 0 := isUnit_iff_ne_zero.mp (D.isUnit_iff_isUnit_det.mp hD)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have he : (basisChange D).det = D.det ^ 2 := by
    simp [basisChange, det_fin_three, det_fin_two]
    ring
  exact he ▸ pow_ne_zero 2 h

theorem complete_mul (A : Pair) (D : Matrix (Fin 2) (Fin 2) ℝ) :
    complete (A * D) = complete A * basisChange D := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [complete, basisChange, det_fin_two, Matrix.transpose_apply, Matrix.of_apply, Matrix.col_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, cross_apply, Matrix.cons_val,
      Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue] <;> dsimp <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def rotation (z : ℂ) : Triple := !![1, 0, 0; 0, z.re, -z.im; 0, z.im, z.re]

theorem rotation_apply (z : ℂ) (v : Fin 3 → ℝ) : rotation z *ᵥ v = axialRotation z v := by
  ext i; fin_cases i <;> simp [axialRotation, rotation, mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem rotation_unit {z : ℂ} (hz : ‖z‖ = 1) : IsUnit (rotation z) := by
  have hn : z.re * z.re + z.im * z.im = 1 := by rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (rotation z).det = 1 := by simpa [rotation, det_fin_three, mul_comm] using hn
  rw [hdet]
  exact isUnit_one

theorem complete_rotation {z : ℂ} (hz : ‖z‖ = 1) (A : Pair) :
    complete (rotation z * A) = rotation z * complete A := by
  have hn : z.re * z.re + z.im * z.im = 1 := by rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [complete, rotation, Matrix.transpose_apply, Matrix.of_apply, Matrix.col_apply, Matrix.mul_apply,
      Fin.sum_univ_three, cross_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue] <;> dsimp <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> first | ring1 | linear_combination (A 1 0 * A 2 1 - A 2 0 * A 1 1) * hn

/-- Identification of three-spaces obtained by matching two independent columns and their
oriented normal vectors. -/
def compare (A P : Pair) : Triple := complete P * (complete A)⁻¹

theorem compare_unit {A P : Pair} (hA : Function.Injective A.mulVec)
    (hP : Function.Injective P.mulVec) : IsUnit (compare A P) :=
  (complete_unit P hP).mul (isUnit_nonsing_inv_iff.mpr (complete_unit A hA))

theorem compare_change_basis (A P : Pair) {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : IsUnit D) :
    compare (A * D) (P * D) = compare A P := by
  simp only [compare, complete_mul, Matrix.mul_inv_rev]
  have hd := (basisChange D).isUnit_iff_isUnit_det.mp (basisChange_unit hD)
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (basisChange D), mul_nonsing_inv _ hd, Matrix.one_mul]

theorem compare_rotation (A P : Pair) {z : ℂ} (hz : ‖z‖ = 1) :
    compare (rotation z * A) P * rotation z = compare A P := by
  simp only [compare, complete_rotation hz, Matrix.mul_inv_rev]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ ((rotation z).isUnit_iff_isUnit_det.mp (rotation_unit hz)),
    Matrix.mul_one]

theorem continuous_complete : Continuous complete := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [complete, cross_apply, Matrix.col] <;> fun_prop

theorem continuousAt_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) : ContinuousAt Inv.inv A := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hA))

theorem continuousAt_compare {A P : Pair} (hA : Function.Injective A.mulVec) :
    ContinuousAt (fun t : Pair × Pair => compare t.1 t.2) (A, P) := by
  have h₁ := continuous_complete.comp (continuous_fst (X := Pair) (Y := Pair))
  have h₂ := continuous_complete.comp (continuous_snd (X := Pair) (Y := Pair))
  have hi := continuousAt_inv_of_isUnit (complete_unit A hA)
  exact (h₂.continuousAt (x := (A, P))).mul
    (hi.comp (f := complete ∘ Prod.fst) (x := (A,P)) h₁.continuousAt)

end
end CompletePlane
end Submission.Obl.Weinstein__compareImmersedSurfaceAxialFrames
