-- Adapted from this LOT tree, o027/x0053 at e231066, SliceJacobian.lean.
import Submission.Lib.MonopoleCurve
import Submission.Obl.Weinstein__hessianSpectralWindows
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge

/-! # Physical zero modes as cokernel vectors of the affine slice derivative -/

noncomputable section

namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs.SliceJacobian

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleCurve
open Submission.Obl.Weinstein__hessianSpectralWindows VariationHilbert SpectralBands
open MeasureTheory Filter Set
open scoped ContDiff Manifold Topology VariationHilbert RealInnerProductSpace

section Projection

variable {X P Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A surjective projection of the tangent kernel allows the corresponding
parameter to be held fixed while solving the linearized residual equation. -/
theorem surjective_state_of_kernel_lift (D : X × P →L[ℝ] Y) (hd : Function.Surjective D)
    (lift : ∀ p : P, ∃ x : X, D (x,p) = 0) :
    Function.Surjective (fun x : X => D (x,0)) := by
  intro y
  obtain ⟨⟨x,p⟩, hy⟩ := hd y
  obtain ⟨v,hv⟩ := lift p
  refine ⟨x-v, ?_⟩
  change D (x-v,0) = y
  rw [show (x-v, (0 : P)) = (x,p) - (v,p) from Prod.ext rfl (sub_self p).symm,
    map_sub, hy, hv, sub_zero]

/-- On a one-dimensional solution curve, a tangent with nonzero coupling
component already supplies all the lifts required for fixed-coupling surjectivity. -/
theorem surjective_state_of_coupling_tangent (D : X × ℝ →L[ℝ] Y) (hd : Function.Surjective D)
    (v : X × ℝ) (hv : D v = 0) (hp : v.2 ≠ 0) :
    Function.Surjective (fun x : X => D (x,0)) := by
  apply surjective_state_of_kernel_lift D hd
  intro e
  refine ⟨(e / v.2) • v.1, ?_⟩
  rw [show ((e/v.2) • v.1,e) = (e/v.2) • v from Prod.ext rfl (div_mul_cancel₀ e hp).symm,
    map_smul, hv, smul_zero]

end Projection

end Submission.Obl.Weinstein__irreducibleActionHalfArcs.SliceJacobian
