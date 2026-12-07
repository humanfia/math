-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/CliffordTrace.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/CliffordTrace.lean.
import Submission.Lib.FramedWeitzenbock.SpinReaction
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedEnergy

/-! # The spin trace in the local heat coefficient -/

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock Submission.Lib.SpinorFrame
open MeasureTheory
open scoped ContDiff Manifold

noncomputable section

/-- The two diagonal entries in the global complex spin frame. -/
def fiberTrace (A : SpinEnd) : ℂ := (A (1,0)).1 + (A (0,1)).2

theorem fiberTrace_spinCliffImag (a : Fin 3 → ℝ) : fiberTrace (spinCliffImag a) = 0 := by
  norm_num [fiberTrace, spinCliffImag, Fin.sum_univ_three, imagCoeff_apply, cliff, smul_eq_mul]

theorem fiberTrace_magnetic_product (a b : Fin 3 → ℝ) :
    fiberTrace ((spinCliffImag a).comp (spinCliffImag b)) = 2*(∑ j, a j * b j : ℝ) := by
  apply Complex.ext <;>
    norm_num [fiberTrace, spinCliffImag, Fin.sum_univ_three, imagCoeff_apply, cliff, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring

theorem magnetic_matrix_square (b : Fin 3 → ℝ) (v : Spinor) :
    spinCliffImag b (spinCliffImag b v) = (∑ j, b j ^ 2) • v := by
  apply Prod.ext <;> apply Complex.ext <;>
    norm_num [spinCliffImag, Fin.sum_univ_three, imagCoeff_apply, cliff, smul_eq_mul,
      Complex.real_smul, sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring

/-- The first curvature correction to a Euclidean Gaussian heat column. -/
def magneticAmplitude (t : ℝ) (b : Fin 3 → ℝ) : SpinEnd :=
  ContinuousLinearMap.id ℂ Spinor + t • spinCliffImag b

/-- Squaring the corrected amplitude leaves a scalar quadratic term, whose
pairing with a variation of the Dirac connection has trace zero. The surviving
term counts the two complex spin components. -/
theorem fiberTrace_weighted_amplitude (a b : Fin 3 → ℝ) (t : ℝ) :
    fiberTrace ((spinCliffImag a).comp ((magneticAmplitude t b).comp (magneticAmplitude t b))) =
      4 * t * (∑ j, a j * b j : ℝ) := by
  let A := spinCliffImag a
  let B := spinCliffImag b
  have hB (v : Spinor) : magneticAmplitude t b (magneticAmplitude t b v) =
      (1 + t^2 * (∑ j, b j^2)) • v + (2*t) • B v := by
    change (v + t • B v) + t • B (v + t • B v) = _
    rw [map_add, map_real_smul B B.continuous, show B (B v) = _ from magnetic_matrix_square b v]
    module
  have h (v : Spinor) : A (magneticAmplitude t b (magneticAmplitude t b v)) =
      (1 + t^2*(∑ j, b j^2)) • A v + (2*t) • A (B v) := by
    rw [hB,map_add,map_real_smul _ A.continuous,map_real_smul _ A.continuous]
  have ht : fiberTrace (A.comp ((magneticAmplitude t b).comp (magneticAmplitude t b))) =
      (1+t^2*(∑ j,b j^2)) • fiberTrace A + (2*t) • fiberTrace (A.comp B) := by
    unfold fiberTrace
    simp only [ContinuousLinearMap.comp_apply,h, Prod.smul_fst,Prod.smul_snd,
      Prod.fst_add,Prod.snd_add, smul_add]
    abel
  rw [ht, fiberTrace_spinCliffImag, smul_zero, zero_add, fiberTrace_magnetic_product,
    Complex.real_smul]
  push_cast
  ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : Submission.Lib.ContactMonopole.BoxCover I M}

/-- The spatial integral of the computed coefficient is the actual framed
Chern–Simons pairing, with the complex spin multiplicity. -/
theorem integrated_magnetic_trace (g : Background a c) (P : OneForm I (M := M))
    (F : TwoForm I (M := M)) (t : ℝ) :
    (∫ x, (fiberTrace ((spinCliffImag (g.frame.components P x)).comp
      ((magneticAmplitude t (g.frame.magnetic F x)).comp
        (magneticAmplitude t (g.frame.magnetic F x))))).re ∂g.vol) = 4*t*pairing g P F := by
  simp only [fiberTrace_weighted_amplitude, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    Complex.ofReal_re, integral_const_mul, pairing]

end
end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
