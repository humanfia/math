-- Adapted from this LOT tree, o070/x0183 at fb27250, TestResidualRows.lean.
-- Adapted from this LOT tree, o060/b5c2657 at b5c2657, TestResidualRows.lean.
-- Adapted from this LOT tree, o060/x0156 at 132c5ae, TestResidualRows.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.QuadraticTests
import Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabRows

/-! # Pointwise decomposition of the based residual for weak spatial tests -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.QuadraticTests

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__expandingSlabGainApproximation
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open VariationHilbert ReferenceFlow ReferenceFlow.Picard HessianGradient SpectralBands MeasureTheory Set Filter
open scoped Manifold ContDiff Interval Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

def fixedSource (h : OneForm I (M := M)) (ρ : ℝ → ℝ) (p : ℝ × M) : Variation :=
  (fun j => ρ p.1*g.frame.components a p.2 j-g.frame.curl (g.frame.components h) p.2 j,0,0)

omit [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless] in
theorem continuous_fixedSource (h : OneForm I (M := M)) {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    Continuous (fixedSource g h ρ) := by
  have row : Continuous (fun p : ℝ × M => fun j => ρ p.1*g.frame.components a p.2 j -
      g.frame.curl (g.frame.components h) p.2 j) := continuous_pi fun j =>
    ((hρ.comp continuous_fst).mul ((Submission.Lib.ReebFlow.contMDiff_oneForm_apply a (g.frame.vec j)).continuous.comp
      continuous_snd)).sub ((ChartAxes.smooth_curl g.frame h j).continuous.comp continuous_snd)
  exact row.prodMk (continuous_const.prodMk continuous_const)

/-- Split off the fixed source and the time derivative at a smooth based field.
The remaining spatial terms are the symmetric reference Hessian and the quadratic
term tested by the physical Hilbert pairing. -/
theorem residual_parts (h : OneForm I (M := M)) (ρ : ℝ → ℝ) {F : ℝ × M → Variation}
    (hF : TimePath.Smooth I F) (t : ℝ) (x : M) :
    let d := TimePath.sectionAt g hF t
    Extended.residual g h ρ F (t,x) = TimePath.dt F (t,x) +
      field g (referenceHessian g d + quadraticDomain g d) x + fixedSource g h ρ (t,x) := by
  intro d
  have dt := TimePath.hasDerivAt_slice hF t x
  have mag (j : Fin 3) : deriv (fun s => (F (s,x)).1 j) t = (TimePath.dt F (t,x)).1 j :=
    (((ContinuousLinearMap.proj j).comp formPart).hasFDerivAt.comp_hasDerivAt t dt).deriv
  have spin : TimePath.dt (fun p => (F p).2.1) (t,x) = (TimePath.dt F (t,x)).2.1 :=
    (spinPart.hasFDerivAt.comp_hasDerivAt t dt).deriv
  have sc : TimePath.dt (fun p => (F p).2.2) (t,x) = (TimePath.dt F (t,x)).2.2 :=
    (gaugePart.hasFDerivAt.comp_hasDerivAt t dt).deriv
  apply Prod.ext
  · funext j
    simp only [map_add,Pi.add_apply,referenceHessian_blocks,quadratic_rows,Extended.residual,Extended.electric,
      Prod.fst_add,Pi.add_apply,fixedSource,mag]
    change _ = (TimePath.dt F (t,x)).1 j +
      (g.frame.curl (fun y => (F (t,y)).1) x j - g.frame.deriv j (fun y => (F (t,y)).2.2) x +
        (-moment j (F (t,x)).2.1)/2) + _
    ring
  · apply Prod.ext
    · change TimePath.dt (fun p => (F p).2.1) (t,x) + _ + _ =
        (TimePath.dt F (t,x)).2.1 + (field g (referenceHessian g d + quadraticDomain g d) x).2.1 + 0
      rw [spin,dirac_row,add_zero]
      exact add_assoc _ _ _
    · simp only [Extended.residual,sc,map_add,Pi.add_apply,referenceHessian_blocks,quadratic_rows,
        Prod.snd_add,fixedSource,add_zero]
      rfl

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.QuadraticTests
