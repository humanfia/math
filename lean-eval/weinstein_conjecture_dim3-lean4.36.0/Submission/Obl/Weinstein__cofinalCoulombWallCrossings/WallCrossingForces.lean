-- Adapted from this LOT tree, o070/x0183 at fb27250, WallCrossingForces.lean.
-- Adapted from this LOT tree, o060/x0156 at cc4c28b, WallCrossingForces.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.TrialHarmonicObservation
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicTransition

/-! # Pointwise magnetic control for both harmonic columns of the stabilized flow -/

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


/-- Choose the sample weight and the wall slope before the cutoff. Their sum
in the physical gradient is an honest magnetic column of the prescribed size,
uniformly along the whole closed scalar interval. -/
theorem wall_magnetic_scale {δ : ℝ} (hδ : 0 < δ) :
    ∃ b > (0:ℝ), ∀ {A R κ : ℝ} (p : HarmonicWall.Transition A R κ),
      κ ≤ b → ∀ n (d : C n) (μ s : ℝ), |μ| ≤ b → s ∈ Icc (-2:ℝ) 2 →
      let c := μ+(s+2)*deriv p.k (trialHeight g n d)
      (∀ x i, |(field g (c • (harmonicGradient g n d).val) x).1 i| ≤ δ) ∧
      ∀ x, (field g (c • (harmonicGradient g n d).val) x).2.1 = 0 := by
  obtain ⟨B,hB,cap⟩ := harmonic_coefficient g hδ
  refine ⟨B/5,by positivity,fun p hk n d μ s hμ hs => ?_⟩
  intro c
  have dk := p.slope (trialHeight g n d)
  have hs0 : 0 ≤ s+2 := by linarith [hs.1]
  have hs4 : s+2 ≤ 4 := by linarith [hs.2]
  have small : |c| ≤ B := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg hs0,abs_of_nonneg dk.1]
    have u := mul_le_mul hs4 (dk.2.trans hk) dk.1 (by norm_num : 0 ≤ (4:ℝ))
    linarith only [hμ,u]
  refine ⟨cap n d c small,fun x => ?_⟩
  change c • (field g (harmonicGradient g n d).val x).2.1 = 0
  rw [harmonic_spinor,smul_zero]

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
