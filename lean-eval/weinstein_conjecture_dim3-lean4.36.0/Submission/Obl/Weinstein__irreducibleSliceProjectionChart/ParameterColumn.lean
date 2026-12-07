-- Adapted from this LOT tree, o008/x0017 at 4866f50, ParameterColumn.lean.
import Submission.Lib.MonopoleCurve
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.PhysicalFredholm

/-! # The curve tangent at a monopole regular with its coupling parameter -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleCurve Submission.Lib.HilbertGraphRange
open Set UniformSpace MeasureTheory SpectralBands Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r : ℝ)

/-- In physical spinor coordinates the coupling derivative has only the
contact-form component in the magnetic equation. -/
def couplingColumn : ℝ →L[ℝ] SectionL2 g :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (smoothAsLp g (ofSmooth g
    (v := fun x => (g.frame.components a x,0,0))
    ((contMDiff_pi_module_iff.mpr (fun j => Submission.Lib.ReebFlow.contMDiff_oneForm_apply a (g.frame.vec j))).prodMk_space
      (contMDiff_const.prodMk_space contMDiff_const))))

theorem couplingColumn_pair (v : Domain g) :
    inner ℝ (couplingColumn g 1) (physicalEquiv g (v : L2 g)) =
      ∫ x, ∑ j, g.frame.components a x j * (field g v x).1 j ∂g.vol := by
  change inner ℝ ((1 : ℝ) • smoothAsLp g _) _ = _
  rw [one_smul,← physicalEquiv_coe,(physicalEquiv g).inner_map_map,Completion.inner_coe,inner_eq]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change fiberPair (g.frame.components a x,0,0) (field g v x) = _
  simp [fiberPair_apply,variationPair,realPair]

variable [I.Boundaryless]

def parameterOperator : (GraphHilbert.Space (operator g hu r 1) × ℝ) →L[ℝ] SectionL2 g :=
  (graphAction g hu r 1).coprod (couplingColumn g)

end Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
