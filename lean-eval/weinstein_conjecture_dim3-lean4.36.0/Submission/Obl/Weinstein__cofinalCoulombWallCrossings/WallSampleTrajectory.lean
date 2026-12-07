-- Adapted from this LOT tree, o070/x0183 at 8a9418b, WallSampleTrajectory.lean.
-- Adapted from this LOT tree, o060/x0156 at cc4c28b, WallSampleTrajectory.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallPhysical
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.WallCrossingAction
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.WallCrossingForces

/-! # The physical action and trajectory of the actual stabilized sample process -/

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


open CappedProfile Submission.Lib.FiniteMorseApproximation
local notation "Params" => unitInterval × unitInterval

variable {A R κ : ℝ} (p : Transition A R κ) (n : ℕ)
  (m : spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock) n → ℝ)
  (hm : ContDiff ℝ ∞ m)

def wallCrossGradient (μ : ℝ) (x : ℝ × Lifted (C n)) : C n :=
  let b := x.2.snd
  physicalGradient g h n (x.1,b) +
    (μ+(x.2.fst+2)*deriv p.k (trialHeight g n b)) • harmonicGradient g n b + ∇ m b

include hm in
theorem smooth_wallCrossGradient (μ : ℝ) : ContDiff ℝ ∞ (wallCrossGradient g h p n m μ) := by
  let fstMap := WithLp.fstL 2 ℝ ℝ (C n)
  let sndMap := WithLp.sndL 2 ℝ ℝ (C n)
  have cS : ContDiff ℝ ∞ (fun x : ℝ × Lifted (C n) => x.2.fst) := fstMap.contDiff.comp contDiff_snd
  have cT : ContDiff ℝ ∞ (fun x : ℝ × Lifted (C n) => x.2.snd) := sndMap.contDiff.comp contDiff_snd
  have cD := (contDiff_infty_iff_deriv.mp p.smooth).2
  exact (((smooth_physicalGradient g h n).comp (contDiff_fst.prodMk cT)).add
    ((contDiff_const.add ((cS.add contDiff_const).mul (cD.comp ((smooth_trialHeight g n).comp cT)))).smul
      ((smooth_harmonic g n).comp cT))).add ((smooth_gradient hm).comp cT)

def wallCrossValue (μ : ℝ) (s : ℝ) (x : Lifted (C n)) : ℝ :=
  liftedAction p (fun b => rampAction g h n μ s b + m b) (trialHeight g n) x

variable {Q : Type*} [Fintype Q] (r : Q → ℝ) (hr : ∀ q, 1 ≤ r q) (L η : ℝ) {B : ℝ} (hB : 0 ≤ B)

local notation "U" => wallFamily g h r L η n p m hm hB
local notation "a₀" => coefficients r L η

def wallSamplePath (t : unitInterval) (i j : Q) (x : Lifted (C n)) (u : ℝ) : Lifted (C n) :=
  ((U).ramps.ramp (t,sampleTime r hr i) (t,sampleTime r hr j)).evolve () 0 u x

theorem smooth_wallSamplePath (t : unitInterval) (i j : Q) (x : Lifted (C n)) :
    ContDiff ℝ ∞ (wallSamplePath g h p n m hm r hr L η hB t i j x) := by
  let b : Params := (t,sampleTime r hr i)
  let c : Params := (t,sampleTime r hr j)
  let f := HarmonicWall.field p (trialPhaseOperator g n) (correctedGradient g h n m)
    (trialHeight g n) (harmonicGradient g n)
  have hf : ContDiff ℝ ∞ f := smooth_field p (trialPhaseOperator g n)
    (smooth_correctedGradient g h n m hm) (smooth_trialHeight g n) (smooth_harmonic g n)
  have rhs : ContDiff ℝ ∞ (fun x : ℝ × Lifted (C n) =>
      RegularizedFlow.truncated f B hB (blend (a₀ b) (a₀ c) x.1,x.2)) :=
    (RegularizedFlow.smooth_truncated hf hB).comp (((blend_smooth _ _).comp contDiff_fst).prodMk contDiff_snd)
  exact RegularizedFlow.path_smooth rhs ((U).derivative b c 0 x)

/-- On the region where truncation agrees with the physical dynamics, the
sample process satisfies the perturbed trial ODE and the calibrated contact
work identity with the exact scalar-wall dissipation. -/
theorem wall_sample_rates (t : unitInterval) (i j : Q) (x : Lifted (C n)) (s : ℝ) :
    let γ := wallSamplePath g h p n m hm r hr L η hB t i j x
    let ρ := blend (r i) (r j)
    let μ := η*Real.exp (L*((t:ℝ)-1))
    let b := (γ s).snd
    let w := wallCrossGradient g h p n m μ (ρ s,γ s)
    ‖γ s‖ ≤ B →
      HasDerivAt (fun z => (γ z).snd) (-tangent (trialPhaseOperator g n b) w) s ∧
      HasDerivAt (fun z => wallCrossValue g h p n m μ (ρ z) (γ z))
        (deriv ρ s / 2 * pairing g a (frameExterior g.frame (h+connectionForm g b.val)) -
          (HarmonicWall.velocity A (p.k (trialHeight g n b)) (γ s).fst)^2 -
          (‖w‖^2+‖scalar (trialPhaseOperator g n b) w‖^2)) s := by
  intro γ ρ μ b w inside
  obtain ⟨ds,db⟩ := wall_sample_ode g h r L η n p m hm hB hr t i j 0 x s inside
  have order : physicalGradient g h n (ρ s,b) + μ • harmonicGradient g n b + ∇ m b +
      (((γ s).fst+2)*deriv p.k (trialHeight g n b)) • harmonicGradient g n b = w := by
    change _ = physicalGradient g h n (ρ s,b) +
      (μ+((γ s).fst+2)*deriv p.k (trialHeight g n b)) • harmonicGradient g n b + ∇ m b
    rw [add_smul]
    abel
  have dr : HasDerivAt ρ (deriv ρ s) s := ((blend_smooth (r i) (r j)).differentiable (by simp) s).hasDerivAt
  have rate := wall_action_rate g h n p μ m hm (γ := γ) dr ds db
  exact ⟨db.congr_deriv (congrArg (fun y => -tangent (trialPhaseOperator g n b) y) order),by
    dsimp only at rate
    rw [← order]
    exact rate⟩

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
