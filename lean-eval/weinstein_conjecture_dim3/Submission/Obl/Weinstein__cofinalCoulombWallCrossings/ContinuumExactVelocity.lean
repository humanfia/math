-- Adapted from this LOT tree, o070/x0183 at fb27250, ContinuumExactVelocity.lean.
-- Adapted from this LOT tree, o060/x0156 at 8b7f673, ContinuumExactVelocity.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.TrialForce
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.ExactCoulombSource

/-! # The full continuum exact projection reads the finite scalar velocity -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (referenceConfig reference_solves onSmooth scalarBlock)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Filter MeasureTheory UniformSpace HessianGradient MorseIndex Set
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "F" => physicalEquiv g
local notation "h₀" => And.left (reference_solves g h)
local notation "g₀" => And.left (reference_solves g 0)
local notation "G₀" => GraphHilbert.testGraph (operator g g₀ 0 1)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)
local notation "C" => spatialSpace D S
local notation "j" => spatialInclusion D S F
local notation "e" => exactInclusion D S F

local notation "X" => exactSpace D S
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open ReferenceFlow
open CorrectedInterior ReferenceFlow.Picard

theorem trial_reference_hessian (v : Domain g) : (D).op v = referenceHessian g v := by
  apply field_injective g
  funext x
  change field g (operator g g₀ 0 1 v) x = _
  rw [CoulombAction.reference_rows g 0,referenceHessian_blocks]
  rfl

/-- Native spatial vectors already satisfy the full continuum Coulomb constraint. -/
theorem exact_project_spatial (n : ℕ) (v : C n) : exactProjection g (j n v) = 0 := by
  change exactProjection g (F (v.val : L2 g)) = 0
  rw [physicalEquiv_coe]
  apply exactProjection_coclosed
  intro x
  have row := no_scalar g ((mem_spatialSpace D S n v.val).mp v.property).2.2 x
  change (field g (operator g g₀ 0 1 v.val) x).2.2 = 0 at row
  rw [CoulombAction.reference_rows] at row
  exact row

theorem exact_project_exact (n : ℕ) (z : X n) :
    exactProjection g (e n z) = smoothAsLp g z.val := by
  change exactProjection g (F (z.val : L2 g)) = _
  rw [physicalEquiv_coe]
  obtain ⟨w,hw,eqn⟩ := z.property
  have fixed := ((mem_scalarSpace D S n w).mp hw).2
  rw [← eqn,trial_reference_hessian]
  simpa only [fixed] using exact_projection_scalar g w

/-- The spinor phase and spatial tangent drop out under the full exact projection.
This identity holds on each finite trial independently of exhaustion. -/
theorem exact_project_velocity (n : ℕ) (d v : C n) :
    exactProjection g (velocity (j n) (e n) (trialPhase g n d.val) v) =
      smoothAsLp g (scalar (trialPhaseOperator g n d) v).val := by
  let z := scalar (trialPhaseOperator g n d) v
  have sp : exactProjection g (trialPhase g n d.val z) = 0 :=
    exactProjection_phase g g₀ 0 1 (smoothAsL4 g d.val) (e n z)
  change exactProjection g (j n (tangent (trialPhaseOperator g n d) v)+(e n z+trialPhase g n d.val z)) = _
  rw [map_add,map_add,exact_project_spatial,exact_project_exact,sp,add_zero,zero_add]

/-- A compensated physical residual bound also controls the error in the recovered
exact scalar column. This estimate has the same constant and uses the full projection. -/
theorem exact_coordinate_error (n : ℕ) (d v k : C n) (y : SectionL2 g) :
    ‖smoothAsLp g (scalar (trialPhaseOperator g n d) v).val - exactProjection g y‖ ≤
      ‖y+j n k-velocity (j n) (e n) (trialPhase g n d.val) v‖ := by
  have contraction (w : SectionL2 g) : ‖exactProjection g w‖ ≤ ‖w‖ := by
    let : CompleteSpace (exactConnections g) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    unfold exactProjection
    exact Submodule.norm_starProjection_apply_le _ _
  have est := contraction (y+j n k-velocity (j n) (e n) (trialPhase g n d.val) v)
  rw [map_sub,map_add,exact_project_spatial,add_zero,exact_project_velocity,norm_sub_rev] at est
  exact est

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
