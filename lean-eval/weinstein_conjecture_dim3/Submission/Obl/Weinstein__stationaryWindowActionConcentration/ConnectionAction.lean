-- Adapted from this LOT tree, o058/x0147 at 069d9be, ConnectionAction.lean.
-- Adapted from this LOT tree, o028/x0139 at 28a70e1, ConnectionAction.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.ActionVariation
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.GaugeResidual

/-! # Magnetic part of the action after translating by the perturbation -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__framedPrimitivePairing (framed_stokes framed_volume_finite)
open Submission.Lib.MonopoleActionArcs
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open MeasureTheory
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Pair a connection displacement with the unit contact covector. -/
def contactLinear (Q : OneForm I (M := M)) : ℝ :=
  ∫ p, ∑ j, g.frame.components a p j * g.frame.components Q p j ∂g.vol

omit [T2Space M] [I.Boundaryless] in
theorem contact_curl (Q : OneForm I (M := M)) :
    pairing g Q (frameExterior g.frame a) = 2 * contactLinear g Q := by
  unfold pairing contactLinear
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun p => by
    change (∑ j, g.frame.components Q p j * g.frame.magnetic (frameExterior g.frame a) p j) =
      2 * ∑ j, g.frame.components a p j * g.frame.components Q p j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [frame_magnetic_curl g.frame (frameExterior_derivative g.frame a),g.adapted]
    ring)

/-- The unshifted critical-value expression of a configuration with connection
h+Q equals its constant reference value plus the quadratic magnetic action
of Q and the contact-linear term. -/
theorem translated_value (h Q : OneForm I (M := M)) (s : ℝ) (w : Configuration I M)
    (potential : w.potential = h+Q) (curvature : IsExteriorDerivative I w.potential w.curvature) :
    (charge g h w - s * energy g 0 w)/2 =
      (-pairing g h (frameExterior g.frame h) + s * pairing g a (frameExterior g.frame h))/2 +
      (pairing g Q (frameExterior g.frame Q))/2 + s * contactLinear g Q := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  have eh := frameExterior_derivative g.frame h
  have eQ := frameExterior_derivative g.frame Q
  have ea := frameExterior_derivative g.frame a
  have add (F : TwoForm I (M := M)) :
      pairing g w.potential F = pairing g h F + pairing g Q F := by
    rw [potential]
    simpa only [one_smul,one_mul] using pairing_variation_left g h Q F 1
  have wh := framed_stokes g eh curvature
  have wQ := framed_stokes g eQ curvature
  have wa := framed_stokes g ea curvature
  rw [add] at wh wQ wa
  have Qh := framed_stokes g eQ eh
  have ha := framed_stokes g eh ea
  have Qa := contact_curl g Q
  unfold charge energy
  rw [add,zero_sub]
  linarith only [wQ,wh,Qh,congrArg (s*·) wa,congrArg (s*·) ha,congrArg (s*·) Qa]

end Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
