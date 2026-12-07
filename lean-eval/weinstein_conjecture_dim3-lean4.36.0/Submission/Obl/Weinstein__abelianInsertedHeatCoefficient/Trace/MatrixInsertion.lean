import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry.SpinTrace

noncomputable section

namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace

open Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry

/-- The finite real source insertion at one pair of points. -/
def matrixInsertion (T : SpinEnd) (b : Fin 3 → ℝ) : ℝ :=
  ∑ j, realPair (T (spinCliffImag b (realSpinAxis j))) (T (realSpinAxis j))

theorem matrixInsertion_smul (k : ℝ) (T : SpinEnd) (b : Fin 3 → ℝ) :
    matrixInsertion (k • T) b = k^2 * matrixInsertion T b := by
  simp only [matrixInsertion, smul_apply, ← spinPair_value, map_smul, smul_eq_mul, ← Finset.mul_sum]
  ring

end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace
