-- Adapted from this LOT tree, o047/x0095 at 8e8414f, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/SpinTrace.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/SpinTrace.lean.
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry.CliffordTrace

/-! # The insertion trace on the four real spin coordinates -/

namespace Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry

open Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock Submission.Lib.SpinorFrame
noncomputable section

def realSpinAxis : Fin 4 → Spinor :=
  ![(1,0), Complex.I • ((1,0) : Spinor), (0,1), Complex.I • ((0,1) : Spinor)]

theorem realSpinAxis_trace (T : SpinEnd) :
    ∑ j, realPair (realSpinAxis j) (T (realSpinAxis j)) = 2*(fiberTrace T).re := by
  have hi : T (Complex.I,0) = Complex.I • T (1,0) := by simpa using T.map_smul Complex.I ((1,0) : Spinor)
  have hj : T (0,Complex.I) = Complex.I • T (0,1) := by simpa using T.map_smul Complex.I ((0,1) : Spinor)
  simp [Fin.sum_univ_four,realSpinAxis,realPair,fiberTrace,hi,hj,Complex.add_re,
    Complex.mul_re,Complex.mul_im,smul_eq_mul]
  ring

theorem spinCliffImag_symmetric (b : Fin 3 → ℝ) (u v : Spinor) :
    spinPair (spinCliffImag b u) v = spinPair u (spinCliffImag b v) := by
  simp only [spinPair_value]
  norm_num [spinCliffImag,Fin.sum_univ_three,imagCoeff_apply,cliff,realPair,
    smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  ring

theorem magneticAmplitude_symmetric (b : Fin 3 → ℝ) (u v : Spinor) (t : ℝ) :
    spinPair (magneticAmplitude t b u) v = spinPair u (magneticAmplitude t b v) := by
  change spinPair (u+t • spinCliffImag b u) v = spinPair u (v+t • spinCliffImag b v)
  simp [spinCliffImag_symmetric]

theorem realSpinAxis_magnetic_trace (a b : Fin 3 → ℝ) (t : ℝ) :
    ∑ j, realPair (magneticAmplitude t b (spinCliffImag a (realSpinAxis j)))
      (magneticAmplitude t b (realSpinAxis j)) = 8*t*∑ i, a i*b i := by
  let A := magneticAmplitude t b
  let T := (spinCliffImag a).comp (A.comp A)
  have move (j : Fin 4) : realPair (A (spinCliffImag a (realSpinAxis j))) (A (realSpinAxis j)) =
      realPair (realSpinAxis j) (T (realSpinAxis j)) := by
    change _ = realPair (realSpinAxis j) (spinCliffImag a (A (A (realSpinAxis j))))
    simp only [← spinPair_value,A,magneticAmplitude_symmetric,spinCliffImag_symmetric]
  change ∑ j, realPair (A (spinCliffImag a (realSpinAxis j))) (A (realSpinAxis j)) = _
  simp_rw [move, realSpinAxis_trace]
  simp only [T,A,fiberTrace_weighted_amplitude,← Complex.ofReal_ofNat,← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring

end
end Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry
