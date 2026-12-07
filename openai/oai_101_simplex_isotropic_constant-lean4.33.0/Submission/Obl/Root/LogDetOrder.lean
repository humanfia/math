import Submission.Lib.MatrixEntropy.LogDet
import Submission.Lib.MatrixEntropy.Completion

open scoped MatrixOrder

namespace Submission.Obl.Root.LogDetOrder

open Submission.Lib.MatrixEntropy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℝ

/-- Log determinant lies below its affine tangent at any positive definite matrix. -/
theorem logdet_tangent {A B : Mat} (hA : A.PosDef) (hB : B.PosDef) :
    Real.log A.det - Real.log B.det ≤ (B⁻¹ * (A - B)).trace := by
  have h := log_det_supporting_plane hA hB.inv
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.log_inv] at h
  have hBi : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B
    (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  rw [Matrix.mul_sub, Matrix.trace_sub, hBi, Matrix.trace_one]
  linarith

/-- The log determinant is monotone in the positive definite order. -/
theorem logdet_mono {A B : Mat} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    Real.log A.det ≤ Real.log B.det := by
  have ht := logdet_tangent hA hB
  have hp := trace_mul_nonneg_of_posSemidef hB.inv.posSemidef (Matrix.le_iff.mp hAB)
  have he : (B⁻¹ * (A - B)).trace = -(B⁻¹ * (B - A)).trace := by
    simp only [Matrix.mul_sub, Matrix.trace_sub]
    ring
  rw [he] at ht
  linarith

/-- A perturbed Hessian order gives the matching trace error in log determinant. -/
theorem logdet_sum_le_trace_error {A B C R : Mat}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef)
    (horder : A + B ≤ (2 : ℝ) • C + R) :
    Real.log A.det + Real.log B.det ≤ 2 * Real.log C.det + (C⁻¹ * R).trace := by
  have ha := logdet_tangent hA hC
  have hb := logdet_tangent hB hC
  have hp := trace_mul_nonneg_of_posSemidef hC.inv.posSemidef (Matrix.le_iff.mp horder)
  have he : (C⁻¹ * (A - C)).trace + (C⁻¹ * (B - C)).trace =
      (C⁻¹ * R).trace - (C⁻¹ * ((2 : ℝ) • C + R - (A + B))).trace := by
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    ring
  linarith

/-- The finite-difference maximum principle needs only this three-matrix comparison. -/
theorem logdet_sum_le {A B C : Mat}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef)
    (horder : A + B ≤ (2 : ℝ) • C) :
    Real.log A.det + Real.log B.det ≤ 2 * Real.log C.det := by
  have ha := logdet_tangent hA hC
  have hb := logdet_tangent hB hC
  have hp := trace_mul_nonneg_of_posSemidef hC.inv.posSemidef (Matrix.le_iff.mp horder)
  have he : (C⁻¹ * (A - C)).trace + (C⁻¹ * (B - C)).trace =
      -(C⁻¹ * ((2 : ℝ) • C - (A + B))).trace := by
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    ring
  linarith

end Submission.Obl.Root.LogDetOrder
