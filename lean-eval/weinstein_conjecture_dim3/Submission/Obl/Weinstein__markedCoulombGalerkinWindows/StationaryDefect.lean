-- Adapted from this LOT tree, o070/x0171 at deb4397, StationaryDefect.lean.
import Submission.Lib.CoulombTrialData
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialPerturbations
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SpatialMeasurement
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.PenalizedAction

/-! The full stationary defect from the corrected projected critical equation. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock reference_solves)
open Set Filter MeasureTheory HessianGradient MorseIndex
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "C" => spatialSpace D (onSmooth g scalarBlock)
local notation "j" => spatialInclusion D (onSmooth g scalarBlock) (physicalEquiv g)
local notation "h₀" => And.left (reference_solves g h)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)
local notation "G₀" => GraphHilbert.testGraph (operator g (And.left (reference_solves g 0)) 0 1)

/-- The harmonic force enters with coefficient one, uniformly on graph balls.
Only the unrestricted perturbation is multiplied by a radius-dependent constant. -/
theorem stationary_residual {R : ℝ} (hR : 0 ≤ R) {P : Set ℝ} (hp : IsCompact P) :
    ∃ A ≥ (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ d : C n, ‖G₀ d.val‖ ≤ R → ∀ r ∈ P,
      ∀ k w : C n, (∀ x, (field g k.val x).2.1 = 0) →
      physicalGradient g h n (r,d) + k + w = 0 →
      ‖monopoleResidual g h₀ 0 (G d.val,r)‖ ≤ ε + ‖k‖ + A*‖w‖ := by
  obtain ⟨A,hA,estimate⟩ := trial_perturbation g h hR hp
  refine ⟨A,hA,fun ε hε => ?_⟩
  filter_upwards [estimate ε hε] with n hn d hd r hr k w hk crit
  let y := monopoleResidual g h₀ 0 (G d.val,r)
  change (j n).adjoint y + k + w = 0 at crit
  have err := hn d hd r hr k w hk
  dsimp only at err
  change ‖y - velocity _ _ _ ((j n).adjoint y+k+w)‖ ≤ _ at err
  simpa only [crit,velocity,tangent,scalar,map_zero,neg_zero,sub_zero,add_zero] using err

theorem fieldConfig_trial {n : ℕ} (d : C n) {r S R δ : ℝ} (hr : 1 ≤ r) (z : ℤ)
    (spin : (∫ x, ‖(fieldConfig g h r d.val).spinor x‖^4 ∂g.vol) ≤ S)
    (size : sobolevSize g (fieldConfig g h r d.val) ≤ R)
    (residual : ‖monopoleResidual g h₀ 0 (G d.val,r)‖^2 ≤ δ)
    (band : degreeBand g r (fieldConfig g h r d.val) n δ z) :
    StationaryTrial g h r S R δ n (fieldConfig g h r d.val) z :=
  ⟨fieldConfig_smooth g h r d.val,fieldConfig_curvature g h r d.val,spin,size,
    (fieldConfig_defect g h hr d.val (no_scalar g ((mem_spatialSpace ..).mp d.property).2.1)).trans residual,band⟩

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
