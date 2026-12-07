-- Adapted from this LOT tree, o070/x0183 at 3141dfd, MeasuredHarmonicWall.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.NativeHarmonicReadout
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.WallFeedbackRegularity

/-! The harmonic wall source is invisible to the exact projection. -/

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
local notation "C" => spatialSpace D S

open Submission.Obl.Weinstein__perturbedRampUpperLimit
open ReferenceFlow
open CorrectedInterior ReferenceFlow.Picard


open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity (couplingTest)

local notation "Z" => LinearMap.range (harmonicDomain g)
local instance measuredHarmonicFinite : FiniteDimensional ℝ Z := by
  let := finite_harmonic g
  exact Module.Finite.range _

/-- Harmonic feedback contributes no exact component to the physical residual. -/
theorem exact_wall_feedback {A R κ : ℝ} (p : HarmonicWall.Transition A R κ) (q : Z) (r μ s : ℝ) :
    exactProjection g (smoothAsLp g (wallFeedback g (Z).subtype p r μ q s)) =
      exactProjection g (couplingColumn g r) := by
  have vanish : exactProjection g (smoothAsLp g (HarmonicPenalty.force q).val) = 0 := by
    obtain ⟨b,hb⟩ := (HarmonicPenalty.force q).property
    rw [← hb]
    exact exactProjection_coclosed g _ ((mem_harmonic g _).mp b.property).2.2
  rw [show couplingColumn g r = r • smoothAsLp g (couplingTest g) from rfl]
  unfold wallFeedback
  simp only [map_add,map_smul,Submodule.subtype_apply,vanish,smul_zero,add_zero]

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
