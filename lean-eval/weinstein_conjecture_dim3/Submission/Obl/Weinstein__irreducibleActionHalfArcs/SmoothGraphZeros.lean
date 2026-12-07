-- Adapted from this LOT tree, o008/x0017 at ea8ec44, SmoothGraphZeros.lean.
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.IterationRegularity
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.SmoothLimit

/-! # Smoothness of all small zeros of the physical monopole graph equation -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open Submission.Obl.Weinstein__coulombMonopoleChartBounds
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleCurve
open MeasureTheory Set Filter UniformSpace
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r : ℝ)

/-- A bordered Hessian inverse at the center ensures every sufficiently small graph zero
is represented by a globally smooth physical variation. -/
theorem bordered_graph_zeros_smooth
    (e : BorderedSpace (operator g hu r 1) ≃L[ℝ] SectionL2 g × ℝ)
    (first : ∀ p, (e p).1 = parameterOperator g hu r p) :
    ∀ᶠ p in 𝓝 (0 : BorderedSpace (operator g hu r 1)), monopoleResidual g hu r p = 0 →
      ∃ v : Domain g, GraphHilbert.testGraph (operator g hu r 1) v = p.1 := by
  let A := operator g hu r 1
  let B := graphBilinear g hu r 1 quadraticFiber
  let P := borderedInverse g hu r e
  let Q := borderedProduct g hu r e first quadraticVariation
  obtain ⟨δ,hδ,converges⟩ := QuadraticIteration.bordered_tendsto B e
  obtain ⟨R,hR,hR₁,hPR,sourceBound⟩ := QuadraticIteration.source_radius Q ‖P‖ hδ
  have hz : ∀ᶠ p : BorderedSpace A in 𝓝 0, ‖p‖ < δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : BorderedSpace A) hδ] with p hp
    simpa only [Metric.mem_ball,dist_zero_right] using hp
  have hs : ∀ᶠ p : BorderedSpace A in 𝓝 0, |(e p).2| < R := by
    have sub : Continuous (fun p : BorderedSpace A => (e p).2) := continuous_snd.comp e.continuous
    have h₀ : Tendsto (fun p : BorderedSpace A => (e p).2) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero,Prod.snd_zero] using sub.continuousAt (x := 0) |>.tendsto
    exact (h₀.eventually (Metric.ball_mem_nhds 0 hR)).mono fun p hp => by
      simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hp
  filter_upwards [hz,hs] with p hp hs
  intro hzero
  let s := (e p).2
  let z := fun n => (QuadraticIteration.source Q s n,s)
  let v := fun n => borderedInverseCore g hu r e first (z n)
  let xs := fun n => P (borderedInclusion A (z n))
  have hzn (n) : ‖z n‖ ≤ R := sourceBound s hs.le n
  have hsmall (n) : ‖xs n‖ ≤ δ := by
    apply (P.le_opNorm _).trans
    rw [(borderedInclusion_isometry A).norm_map_of_map_zero (borderedInclusion A).map_zero]
    exact (mul_le_mul_of_nonneg_left (hzn n) (norm_nonneg P)).trans hPR
  have hnext n : (z (n+1)).1 = -Q (z n) (z n) := rfl
  have eqp : e p = (-B p.1 p.1,s) := by
    refine Prod.ext ?_ rfl
    exact (first p).trans (eq_neg_of_add_eq_zero_left hzero)
  have hx : Tendsto xs atTop (𝓝 p) :=
    converges xs p s hsmall hp.le (fun n => bordered_iteration_step g hu r e first (z n) (z (n+1)) (hnext n)) eqp
  have htest : (fun n => GraphHilbert.testGraph A (v n)) = fun n => (xs n).1 :=
    funext fun n => borderedInverseCore_test g hu r e first (z n)
  apply smooth_of_uniform_orders g hu r 1 v p.1
  · exact iteration_all_orders g hu r e first z (fun n => (hzn n).trans hR₁) hnext
  · rw [htest]
    exact continuous_fst.continuousAt.tendsto.comp hx

end Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
