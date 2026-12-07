-- From this LOT tree, o040/x0107 on x0090 at a67b37a, PhaseTransport.lean.
import Submission.Lib.MonopoleCurve
import Submission.Lib.MonopoleCoulomb
import Submission.Obl.Weinstein__hessianSpectralWindows.GaugeSpectrum

/-! # Transport of the endpoint kernel and coupling test under a smooth phase -/

namespace Submission.Obl.Weinstein__parametricIrreducibleTransversality

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleCurve
open Submission.Lib.MonopoleCoulomb Submission.Obl.Weinstein__hessianSpectralWindows
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M}

theorem regularity_of_phaseRelated (g : Background a c) {u w : Configuration I M}
    (r : ℝ) (h : PhaseRelated u w) :
    (ParameterRegular g r w → ParameterRegular g r u) ∧ (inGap g r w 1 0 → inGap g r u 1 0) := by
  obtain ⟨q, hq, hunit, _, hspin, hpot⟩ := h
  have hB (x j) : 1 * g.frame.components w.potential x j =
      1 * g.frame.components u.potential x j + g.frame.components (phaseConnection hq) x j := by
    simpa only [one_mul, Frame.components, phaseConnection_apply] using hpot x (g.frame.vec j x)
  have hΦ (x) : (1 * Real.sqrt (2 * r)) • w.spinor x =
      q x • ((1 * Real.sqrt (2 * r)) • u.spinor x) := by
    rw [hspin, smul_comm]
  refine ⟨?_, (spectrum_gauge_equivalent g hq hunit hB hΦ 0).1.mpr⟩
  intro hreg v hv ha
  let e := changeVariationEquiv q hunit
  apply e.injective
  rw [map_zero]
  apply hreg (e v) _ ha
  refine ⟨changeVariation_smooth hq hv.1, fun x => ?_⟩
  change hessian g r w 1 (fun y => changeVariation (q y) (v y)) x = _
  rw [hessian_phase_intertwines g hq hunit hB hΦ hv.1 x, hv.2 x, zero_smul, map_zero, zero_smul]

end Submission.Obl.Weinstein__parametricIrreducibleTransversality
