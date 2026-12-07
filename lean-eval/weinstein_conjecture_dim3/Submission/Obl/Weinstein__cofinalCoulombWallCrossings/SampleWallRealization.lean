-- Adapted from this LOT tree, o070/x0183 at 3141dfd, SampleWallRealization.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.NativeWallCompactness
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.TwistedSampleColumns
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.MeasuredHarmonicWall

/-! Realization of a complete sample wall limit with its native signed scalar column. -/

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
open CorrectedInterior SpatialFiberMaps Set Filter UniformSpace MorseIndex MeasureTheory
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
local notation "e" => exactInclusion D S F
local notation "g₀" => And.left (reference_solves g (0 : OneForm I (M := M)))
local notation "A" => operator g g₀ 0 1
local notation "X" => GraphHilbert.Space A
local notation "K" => GraphHilbert.testGraph A
local notation "L" => graphL4 g g₀ 0 1
local notation "J" => graphValue g g₀ 0 1
local notation "T" => graphAction g g₀ 0 1
local notation "B" => exactProjection g
local notation "σ" => GaugePrimitive.phaseMap g g₀ 0 1
local notation "P" => extendedSpatialProjection D S F
local notation "Eₙ" => finiteExactProjection g
local notation "W" => Lp Variation 4 g.vol

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "Ω" => LinearMap.range (harmonicDomain g)
local notation "Q" => graphBilinear g g₀ 0 1 quadraticFiber
local notation "d₀" => connectionColumn g h

local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have eq : (4:ℝ≥0)⁻¹+4⁻¹=2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add,ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num),ENNReal.coe_ofNat] using congrArg (fun t : ℝ≥0 => (t:ℝ≥0∞)) eq

local instance : FiniteDimensional ℝ Ω := by
  let := finite_harmonic g
  exact Module.Finite.range _

variable {a₀ u κ : ℝ} (p : HarmonicWall.Transition a₀ u κ)

local notation "h₁" => And.left (reference_solves g h)
local notation "K₁" => GraphHilbert.testGraph (operator g h₁ 0 1)

set_option maxHeartbeats 1600000

/-- For a sample-to-sample leg the interpolation parameter is one. Its limit
has smooth physical fields and the signed exact column at the physical reference. -/
theorem WallGraphSolution.sample_columns [ConnectedSpace M]
    {v : C(ℝ,X)} {q : C(ℝ,WallProfileSpace Ω)} (sol : WallGraphSolution g h p q v)
    {ρ : ℝ → ℝ} (sr : ContDiff ℝ ∞ ρ) {μ : ℝ}
    (one : ∀ t, (q t).1.1 = 1) (ramp : ∀ t, (q t).1.2.1 = ρ t) (weight : ∀ t, (q t).1.2.2 = μ) :
    ∃ u b : ℝ → Domain g, (∀ t, K (u t) = v t) ∧
      TimePath.Smooth I (fun s : ℝ × M => field g (u s.1) s.2) ∧
      TimePath.Smooth I (fun s : ℝ × M => field g (b s.1) s.2) ∧
      ∀ t, smoothAsLp g (A (b t)) = -B (monopoleResidual g h₁ 0 (K₁ (u t),ρ t)) := by
  have sa : ContDiff ℝ ∞ (fun t : ℝ => (q t).1.1) := (funext one).symm ▸ contDiff_const
  have sc : ContDiff ℝ ∞ (fun t : ℝ => (q t).1.2.1) := (funext ramp).symm ▸ sr
  have sm : ContDiff ℝ ∞ (fun t : ℝ => (q t).1.2.2) := (funext weight).symm ▸ contDiff_const
  obtain ⟨_,src⟩ := coupled_wall_lifts g 0 (D).resolution d₀ (harmonicRead g) (Ω).subtype p
    sa sc sm v.continuous sol.scalar sol.spatial
  apply twisted_sample_columns g h (D).resolution (fun t => limitWallField g p (q t) (v t)) src
    ρ v.continuous (fun t => (sol.rows t).1) _ _
  · intro t
    change B (smoothAsLp g (wallFeedback g (Ω).subtype p _ _ _ _)) = _
    rw [exact_wall_feedback,ramp]
  · intro t
    simpa only [one,one_smul] using sol.spatial t

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
