-- Adapted from this LOT tree, o070/x0183 at fb27250, WallCrossingAction.lean.
-- Adapted from this LOT tree, o060/x0156 at cc4c28b, WallCrossingAction.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.WallWork
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallEvolution
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.AugmentedTrialBudget

/-! # Exact physical action balance along a trajectory of the stabilized trial system -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (referenceConfig reference_solves onSmooth scalarBlock formTest connectionForm connection_components)
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleActionArcs Submission.Lib.SpinorFrame
open Submission.Lib.ReebFlow (contMDiff_oneForm_apply)
open Set MeasureTheory MorseIndex SpectralBands HessianGradient Module
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__expandingSlabGainApproximation
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "h₀" => And.left (reference_solves g h)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)


local notation "X" => exactSpace D S



open scoped Gradient
open HarmonicWall

set_option maxHeartbeats 1000000 in
/-- Add the action calibration, the marked Morse correction and the actual
cubic wall before differentiating the physical crossing. The real auxiliary
coordinate contributes its full squared time derivative. -/
theorem wall_action_rate (n : ℕ) {A R κ : ℝ} (p : Transition A R κ) (μ : ℝ)
    (m : C n → ℝ) (hm : ContDiff ℝ ∞ m) {ρ : ℝ → ℝ} {γ : ℝ → Lifted (C n)} {t v : ℝ}
    (dr : HasDerivAt ρ v t)
    (ds : HasDerivAt (fun s => (γ s).fst)
      (HarmonicWall.velocity A (p.k (trialHeight g n (γ t).snd)) (γ t).fst) t)
    (dx : HasDerivAt (fun s => (γ s).snd)
      (-tangent (trialPhaseOperator g n (γ t).snd)
        (physicalGradient g h n (ρ t,(γ t).snd) + μ • harmonicGradient g n (γ t).snd + ∇ m (γ t).snd +
          (((γ t).fst+2)*deriv p.k (trialHeight g n (γ t).snd)) • harmonicGradient g n (γ t).snd)) t) :
    let y := (γ t).snd
    let w := physicalGradient g h n (ρ t,y) + μ • harmonicGradient g n y + ∇ m y +
      (((γ t).fst+2)*deriv p.k (trialHeight g n y)) • harmonicGradient g n y
    HasDerivAt (fun s => liftedAction p (fun b => rampAction g h n μ (ρ s) b + m b) (trialHeight g n) (γ s))
      (v / 2 * pairing g a (frameExterior g.frame (h+connectionForm g y.val)) -
        (HarmonicWall.velocity A (p.k (trialHeight g n y)) (γ t).fst)^2 -
        (‖w‖^2+‖scalar (trialPhaseOperator g n y) w‖^2)) t := by
  intro y w
  let f (s : ℝ) (b : C n) := rampAction g h n μ s b + m b
  let r := physicalGradient g h n (ρ t,y) + μ • harmonicGradient g n y + ∇ m y
  let u := harmonicGradient g n y
  let L := trialPhaseOperator g n y
  let V := liftedGradient p (trialHeight g n) (γ t) r u
  let iso := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (C n)
  have comp := downward_components p L (trialHeight g n) (γ t) r u
  have both : HasDerivAt γ (-tangent (includePhysical.comp L) V) t := by
    have combined := iso.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (ds.prodMk dx)
    apply combined.congr_deriv
    apply iso.injective
    exact Prod.ext comp.1.symm comp.2.symm
  have smooth : ContDiff ℝ ∞ (Function.uncurry f) :=
    (smooth_rampAction g h n μ).add (hm.comp contDiff_snd)
  have grad : HasGradientAt (f (ρ t)) r y :=
    correction_gradient (rampAction_gradient g h n (ρ t) μ y) (hm.differentiable (by simp) y)
  have height : ContDiff ℝ ∞ (trialHeight g n) :=
    HarmonicPenalty.smooth_height.comp (trialHarmonic g n).orthogonalProjectionOnto.contDiff
  have rate := ramp_work p f (trialHeight g n) smooth height (q := ρ) (x := γ) (t := t) dr L grad (gradient_trialHeight g n y) both
  have atField : ContDiff ℝ ∞ (fun s : ℝ => (s,y)) := contDiff_id.prodMk (contDiff_const (c := y))
  have smoothParam := smooth.comp atField
  have parameter := (smoothParam.differentiable (by simp) (ρ t)).hasFDerivAt.comp_hasDerivAt t dr
  have frozen : HasDerivAt (fun s => f (ρ s) y)
      (v / 2 * pairing g a (frameExterior g.frame (h+connectionForm g y.val))) t :=
    (coupling_work g h n μ y dr).add_const (m y)
  have front := parameter.unique frozen
  change fderiv ℝ (fun a => f a y) (ρ t) v = _ at front
  change HasDerivAt (fun a => liftedAction p (f (ρ a)) (trialHeight g n) (γ a))
    (fderiv ℝ (fun a => f a y) (ρ t) v -
      (HarmonicWall.velocity A (p.k (trialHeight g n y)) (γ t).fst)^2 -
      (‖w‖^2+‖scalar L w‖^2)) t at rate
  rw [front] at rate
  exact rate

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
