-- Adapted from this LOT tree, o070/x0183 at fb27250, NativeBudget.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, NativeBudget.lean.
-- Adapted from this LOT tree, o060/x0156 at e7784ef, NativeBudget.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.NativeCrossing
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.MeasuredWindow
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CollarBudget
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.PowerLimit

/-! # The physical collar budgets of actual finite sample crossings -/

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

open CappedProfile Submission.Lib.FiniteMorseApproximation

variable {Q : Type*} [Fintype Q] (r : Q → ℝ) (hr : ∀ q, 1 ≤ r q) (L η : ℝ) (n : ℕ) {R : ℝ} (hR : 0 ≤ R)

local notation "U" => sampledFamily g h r L η n hR
local notation "a₀" => coefficients r L η

variable (i₀ : ℕ) (N : Set (spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock) n)) (good : Set unitInterval)

local notation "e" => coordinates g n
local notation "P" => nativeFamily g h r hr L η n hR i₀ N good (sampleOffset g h r)

open Filter
open scoped Interval Topology

/-- The energy and work measured on the actual extended trajectory agree at each
time with the realized velocity norm and the physical contact pairing. -/
theorem trajectory_rates (ρ : ℝ → ℝ) (d v : ℝ → C n) (z : ℝ → X n) (hd : ContDiff ℝ ∞ d)
    (hz : ContDiff ℝ ∞ z) (scalar_eq : ∀ u, z u = scalar (trialPhaseOperator g n (d u)) (v u))
    (dx : ∀ u, HasDerivAt d (-tangent (trialPhaseOperator g n (d u)) (v u)) u) (u : ℝ) :
    let F := trajectoryField g h n d z
    let hF := smooth_trajectoryField g h n hd hz
    ‖KineticTests.path g (KineticTests.smooth_velocity g hF) u‖^2 = ‖velocityDomain g n (d u) (v u)‖^2 ∧
    contactPower g ρ (fun p => (F p).1) u =
      deriv ρ u / 2 * pairing g a (frameExterior g.frame (h+connectionForm g (d u).val)) := by
  intro F hF
  obtain ⟨Q,cyl,eqn,kin⟩ := trajectory_kinetic g h n d v z hd hz scalar_eq dx
  constructor
  · have measured := KineticTests.gauged_kinetic g Q cyl u
    simpa only [eqn,kin] using measured
  · change contactPower g ρ (fun p => (trajectoryField g h n d z p).1) u = _
    rw [← eqn,power_gauged]
    exact congrArg (deriv ρ u / 2 * ·) (trajectory_pairing g h n d z Q cyl eqn u).symm

local notation "g₀" => And.left (reference_solves g 0)
local notation "G₀" => GraphHilbert.testGraph (operator g g₀ 0 1)

def sampleField (t : unitInterval) (p q : Q) (x : C n) :=
  let μ := η * Real.exp (L*((t:ℝ)-1))
  let ρ := blend (r p) (r q)
  let d := samplePath g h r hr L η n hR t p q x
  let v := rampGradient g h n μ ρ d
  trajectoryField g h n d (fun u => scalar (trialPhaseOperator g n (d u)) (v u))

theorem smooth_sampleField (t : unitInterval) (p q : Q) (x : C n) :
    TimePath.Smooth I (sampleField g h r hr L η n hR t p q x) := by
  let μ := η * Real.exp (L*((t:ℝ)-1))
  let ρ := blend (r p) (r q)
  let d := samplePath g h r hr L η n hR t p q x
  let v := rampGradient g h n μ ρ d
  let z := fun u => scalar (trialPhaseOperator g n (d u)) (v u)
  have hd : ContDiff ℝ ∞ d := smooth_samplePath g h r hr L η n hR t p q x
  have hv : ContDiff ℝ ∞ v := smooth_rampGradient g h n μ (blend_smooth (r p) (r q)) hd
  have hz : ContDiff ℝ ∞ z := smooth_trial_scalar g n hd hv
  change TimePath.Smooth I (trajectoryField g h n d z)
  exact smooth_trajectoryField g h n hd hz

/-- One cofinal collection of cutoffs works for every confined ordinary crossing
on the specified raw graph ball, simultaneously on all finite collar intervals. -/
theorem native_collar_budget (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {R : ℝ} (hR : 0 ≤ R) (i₀ : ℕ) (N : Set (C n)) (good : Set unitInterval)
      (t : unitInterval) (p q : Q) (l v : ℝ) (x : C n),
      let P₀ := nativeFamily g h r hr L η n hR i₀ N good (sampleOffset g h r)
      let ρ := blend (r p) (r q)
      let F := sampleField g h r hr L η n hR t p q x
      let hF := smooth_sampleField g h r hr L η n hR t p q x
      (∀ d ∈ N, ‖d‖ ≤ R ∧ ‖G₀ d.val‖ ≤ B) →
      P₀.Crosses L t p q l v (coordinates g n x) →
      ∀ s ≤ 0, ∀ u ≥ 1, (∫ k in s..u, ‖KineticTests.path g (KineticTests.smooth_velocity g hF) k‖^2) ≤
        (1+ε^2)*((∫ k in s..u, contactPower g ρ (fun z => (F z).1) k) - (v-l)) := by
  filter_upwards [trial_kinetic_factor g B hε] with n hn R hR i₀ N good t p q l v x
  intro P₀ ρ F hF block cross s hs u hu
  let μ := η * Real.exp (L*((t:ℝ)-1))
  let d := samplePath g h r hr L η n hR t p q x
  let y := rampGradient g h n μ ρ d
  let z := fun k => scalar (trialPhaseOperator g n (d k)) (y k)
  let A := fun k => rampAction g h n μ (ρ k) (d k)
  obtain ⟨inc,first,last⟩ := native_crossing_levels g h r hr L η n hR i₀ N good t p q l v x cross
  have inside (k : ℝ) := block (d k) (inc k)
  have hd := smooth_samplePath g h r hr L η n hR t p q x
  have hv := smooth_rampGradient g h n μ (blend_smooth (r p) (r q)) hd
  have hz := smooth_trial_scalar g n hd hv
  have dx (k : ℝ) := sample_derivative g h r L η n hR hr t p q 0 x k (inside k).1
  apply collar_budget (A := A) (by positivity) (by linarith)
    ((KineticTests.path g (KineticTests.smooth_velocity g hF)).continuous.norm.pow 2)
    (continuous_contactPower g (blend_smooth _ _) (formPart.contDiff.contMDiff.comp hF)) _ (first s hs) (last u hu)
  intro k _
  have rates := trajectory_rates g h n ρ d y z hd hz (fun _ => rfl) dx k
  have eqn := sample_action_derivative g h r hr L η n hR t p q 0 x k (inside k).1
  refine ⟨_,eqn,?_⟩
  change ‖KineticTests.path g (KineticTests.smooth_velocity g hF) k‖^2 ≤ (1+ε^2)*
    (contactPower g ρ (fun p => (F p).1) k -
      (deriv ρ k / 2 * pairing g a (frameExterior g.frame (h+connectionForm g (d k).val)) -
        (‖y k‖^2+‖z k‖^2)))
  have kr : ‖KineticTests.path g (KineticTests.smooth_velocity g hF) k‖^2 =
      ‖velocityDomain g n (d k) (y k)‖^2 := rates.1
  have pr : contactPower g ρ (fun p => (F p).1) k =
      deriv ρ k / 2 * pairing g a (frameExterior g.frame (h+connectionForm g (d k).val)) := rates.2
  rw [kr,pr,sub_sub_cancel]
  rw [← norm_smoothAsLp g (velocityDomain g n (d k) (y k)),velocityDomain_measured]
  exact hn (d k) (inside k).2 (y k)

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
