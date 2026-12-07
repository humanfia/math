-- Adapted from this LOT tree, o070/x0183 at 3141dfd, TwistedSampleColumns.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.GraphSourceColumn
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.TwistedGraphRegularity
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.ReferenceConnectionTwist

/-! The native scalar column when the sample graph limit is taken in the original reference. -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers (SmoothLift)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (reference_solves scalarBlock onSmooth)
open Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SpatialFiberMaps
open Set Function MeasureTheory UniformSpace HessianGradient
open scoped Manifold ContDiff GraphHilbert VariationHilbert Topology ENNReal NNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g (0 : OneForm I (M := M)))
local notation "A" => operator g h₀ 0 1
local notation "X" => GraphHilbert.Space A
local notation "K" => GraphHilbert.testGraph A
local notation "J" => graphValue g h₀ 0 1
local notation "T" => graphAction g h₀ 0 1
local notation "L" => graphL4 g h₀ 0 1
local notation "U" => ShiftedHessian.inverse g h₀ 0 1
local notation "G" => ShiftedHessian.graphInverse g h₀ 0 1
local notation "P" => powerMap g h₀ 0 1 0 CorrectedInterior.spatialRows
local notation "h₁" => And.left (reference_solves g h)
local notation "K₁" => GraphHilbert.testGraph (operator g h₁ 0 1)
local notation "Z" => powerMap g h₀ 0 1 0 scalarBlock
local notation "S" => onSmooth g scalarBlock
local notation "Q" => graphBilinear g h₀ 0 1 quadraticFiber
local notation "σ" => GaugePrimitive.phaseMap g h₀ 0 1
local notation "B" => CorrectedInterior.exactProjection g


open CorrectedInterior
set_option maxHeartbeats 1600000

variable [ConnectedSpace M]

/-- Samples use interpolation one. The exact projection of the twisted
source then agrees with the residual at the physical reference. -/
theorem twisted_sample_columns (res : DiscreteSpectral.Resolution A) {x : ℝ → X}
    (β : ℝ → Domain g) (src : ∀ k, SmoothLift G k (fun t => K (β t))) (ρ : ℝ → ℝ)
    (cx : Continuous x) (sp : ∀ t, P (x t) = x t)
    (external : ∀ t, B (smoothAsLp g (β t)) = B (couplingColumn g (ρ t)))
    (flow : ∀ t, let f := Q (x t) (x t)+(Q (x t) (K (connectionColumn g h))+smoothAsLp g (β t))
      HasDerivAt (fun s => J (x s)) (-(T (x t)+(f-B f-σ (L (x t)) (B f)))) t) :
    ∃ u b : ℝ → Domain g, (∀ t, K (u t) = x t) ∧
      TimePath.Smooth I (fun p : ℝ × M => field g (u p.1) p.2) ∧
      TimePath.Smooth I (fun p : ℝ × M => field g (b p.1) p.2) ∧
      ∀ t, smoothAsLp g (A (b t)) = -B (monopoleResidual g h₁ 0 (K₁ (u t),ρ t)) := by
  obtain ⟨u,z,core,su,sz,_,pure,col,_⟩ := smooth_twisted_solution_column g 0 res
    (connectionColumn g h) β src (α := fun _ => (1:ℝ)) contDiff_const cx sp
    (fun t => by simpa only [one_smul] using flow t)
  refine ⟨u,fun t => S (z t),core,su,scalarBlock.contDiff.contMDiff.comp sz,fun t => ?_⟩
  have linear : B (T (x t)) = 0 := by
    rw [← core t,graphAction_test,physicalEquiv_coe]
    exact exactProjection_reference g 0 (u t) (pure t)
  have raw := interpolated_residual g h (u t) (ρ t) 1
  simp only [sub_self,zero_smul,one_smul,zero_add,core] at raw
  rw [raw]
  simpa only [map_add,linear,zero_add,one_smul,external] using col t

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
