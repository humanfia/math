-- Adapted from this LOT tree, o070/x0182 at c39ddc1, NativeMorseControl.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.MetricMorseSource
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GraphBlock
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialVelocity

/-! # Tolerances for measured Morse velocities on physical graph balls -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (reference_solves onSmooth scalarBlock onMeasured)
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Set Filter UniformSpace MorseIndex MeasureTheory
open scoped Manifold ContDiff Topology GraphHilbert VariationHilbert NNReal ENNReal RealInnerProductSpace
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "F" => physicalEquiv g
local notation "C" => spatialSpace D S
local notation "j" => spatialInclusion D S F

def nativeGraphBall (n : ℕ) (R : ℝ) : Set (C n) := {d | ‖windowGraph g n d‖ ≤ R}

def morseVelocity (n : ℕ) (w : C n → C n) (x : C n) : C n :=
  tangent (trialPhaseOperator g n x) (w x)

def morseMeasurement (n : ℕ) (w : C n → C n) (x : C n) : SectionL2 g :=
  j n (morseVelocity g n w x)

structure SmallNativeVelocity (n : ℕ) (R ε : ℝ) (w : C n → C n) : Prop where
  compact : IsCompact (morseMeasurement g n w '' nativeGraphBall g n R)
  size : ∀ x ∈ nativeGraphBall g n R, ‖morseMeasurement g n w x‖ ≤ ε
  lip : LipschitzOnWith 1 (morseMeasurement g n w) (nativeGraphBall g n R)

/-- On each cutoff a sufficiently small ordinary gradient and Hessian make the
full measured Coulomb velocity small and Lipschitz along every trajectory. -/
theorem native_morse_tolerance (n : ℕ) (R ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ δ > (0:ℝ), ∀ w : C n → C n, Differentiable ℝ w →
      (∀ x ∈ nativeGraphBall g n R, ‖w x‖ ≤ δ ∧ ‖fderiv ℝ w x‖ ≤ δ) → SmallNativeVelocity g n R ε w := by
  have ball : nativeGraphBall g n R = (windowGraph g n) ⁻¹' Metric.closedBall 0 R := by
    ext x; simp [nativeGraphBall,Metric.mem_closedBall]
  have closed : IsClosed (nativeGraphBall g n R) := isClosed_le (windowGraph g n).continuous.norm continuous_const
  have compact : IsCompact (nativeGraphBall g n R) := by
    apply (isCompact_closedBall (0 : C n) R).of_isClosed_subset closed
    intro x hx
    simpa only [Metric.mem_closedBall,dist_zero_right] using (windowGraph_dominates g n x).trans hx
  have convex : Convex ℝ (nativeGraphBall g n R) := ball ▸ (convex_closedBall _ _).linear_preimage _
  obtain ⟨δ,hδ,test⟩ := small_metric_source (j n) (fun x => (window_norm F _ x).le)
    (trialPhaseOperator g n) compact convex hε
  refine ⟨δ,hδ,fun w diff small => ?_⟩
  obtain ⟨range,size,lip⟩ := test w (fun x _ => diff x) small
  have le : ε.toNNReal ≤ 1 := by change (ε.toNNReal : ℝ) ≤ (1 : ℝ); rwa [Real.coe_toNNReal ε hε.le]
  exact ⟨range,size,lip.weaken le⟩

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
