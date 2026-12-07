import Mathlib

namespace Submission.Obl.SphereFlow__PIC__complement_trace_inequality

open Matrix
open scoped MatrixOrder

/-- The trace pairing of two positive semidefinite real matrices is nonnegative. -/
theorem trace_mul_nonneg {ι : Type*} [Fintype ι]
    {M N : Matrix ι ι ℝ} (hM : M.PosSemidef) (hN : N.PosSemidef) :
    0 ≤ (M * N).trace := by
  classical
  have hS : (CFC.sqrt M).conjTranspose = CFC.sqrt M :=
    (CFC.sqrt_nonneg M).posSemidef.isHermitian
  have h := (hN.mul_mul_conjTranspose_same (CFC.sqrt M)).trace_nonneg
  rw [hS, Matrix.trace_mul_cycle] at h
  rwa [CFC.sqrt_mul_sqrt_self M hM.nonneg] at h

end Submission.Obl.SphereFlow__PIC__complement_trace_inequality
