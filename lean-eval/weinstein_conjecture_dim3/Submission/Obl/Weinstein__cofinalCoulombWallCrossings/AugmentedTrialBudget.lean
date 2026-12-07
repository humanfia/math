-- Adapted from this LOT tree, o070/x0183 at fb27250, AugmentedTrialBudget.lean.
-- Adapted from this LOT tree, o060/x0156 at 5d48e87, AugmentedTrialBudget.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.NativeBudget
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CofinalTrialErrors

/-! # Physical collar energy from an augmented action on a perturbed trial path -/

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


open Filter
open scoped Interval Topology
local notation "j" => spatialInclusion D S (physicalEquiv g)
local notation "e" => exactInclusion D S (physicalEquiv g)

/-- The dissipation in any additional coordinate is retained in the finite
action inequality. Each entire collar controls the kinetic energy of the
physical trajectory with the same multiplicative constant. -/
theorem augmented_trial_budget (n : ℕ) (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (d v : ℝ → C n) (z : ℝ → X n) (hd : ContDiff ℝ ∞ d) (hz : ContDiff ℝ ∞ z)
    (scalar_eq : ∀ t, z t = scalar (trialPhaseOperator g n (d t)) (v t))
    (dx : ∀ t, HasDerivAt d (-tangent (trialPhaseOperator g n (d t)) (v t)) t)
    (A : ℝ → ℝ) (α l high : ℝ)
    (kin : ∀ t, ‖velocity (j n) (e n) (trialPhase g n (d t).val) (v t)‖^2 ≤
      (1+α^2)*(‖v t‖^2+‖z t‖^2))
    (loss : ∀ t, ∃ b, HasDerivAt A b t ∧
      b ≤ deriv ρ t / 2 * pairing g a (frameExterior g.frame (h+connectionForm g (d t).val)) -
        (‖v t‖^2+‖z t‖^2))
    (left : ∀ s ≤ 0, A s ≤ l) (right : ∀ t ≥ 1, high ≤ A t)
    {s t : ℝ} (hs : s ≤ 0) (ht : 1 ≤ t) :
    let F := trajectoryField g h n d z
    let hF := smooth_trajectoryField g h n hd hz
    (∫ u in s..t, ‖KineticTests.path g (KineticTests.smooth_velocity g hF) u‖^2) ≤
      (1+α^2)*((∫ u in s..t, contactPower g ρ (fun p => (F p).1) u) - (high-l)) := by
  intro F hF
  apply collar_budget (A := A) (by positivity) (by linarith)
    ((KineticTests.path g (KineticTests.smooth_velocity g hF)).continuous.norm.pow 2)
    (continuous_contactPower g hρ (formPart.contDiff.contMDiff.comp hF)) _ (left s hs) (right t ht)
  intro u _
  obtain ⟨b,db,ub⟩ := loss u
  refine ⟨b,db,?_⟩
  obtain ⟨measured,work⟩ := trajectory_rates g h n ρ d v z hd hz scalar_eq dx u
  change ‖KineticTests.path g (KineticTests.smooth_velocity g hF) u‖^2 ≤
    (1+α^2)*(contactPower g ρ (fun p => (F p).1) u-b)
  rw [measured,work,← norm_smoothAsLp g (velocityDomain g n (d u) (v u)),velocityDomain_measured]
  exact (kin u).trans (mul_le_mul_of_nonneg_left (by linarith only [ub]) (by positivity))

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
