-- Adapted from this LOT tree, o070/x0183 at fb27250, TrialForce.lean.
-- Adapted from this LOT tree, o060/b5c2657 at b5c2657, TrialForce.lean.
-- Adapted from this LOT tree, o060/x0156 at 41bfad9, TrialForce.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialPerturbations
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.TrialObservations
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.MeasuredForceTests

/-! # Bounded magnetic forcing and vanishing measured error for actual finite trajectories -/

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
open QuadraticTests

/-- Extract the entire connection-only force before measuring the residual
of the physical equation. The arbitrary small finite perturbation retains a
uniform operator norm on the fixed graph ball. -/
theorem compensated_perturbation {R : ℝ} (hR : 0 ≤ R) {P : Set ℝ} (hp : IsCompact P) :
    ∃ A ≥ (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ d : C n, ‖G₀ d.val‖ ≤ R → ∀ s ∈ P,
      ∀ k w : C n, (∀ x, (field g k.val x).2.1 = 0) →
      let y := monopoleResidual g h₀ 0 (G d.val,s)
      ‖y+j n k-velocity (j n) (e n) (trialPhase g n d.val) ((j n).adjoint y+k+w)‖ ≤ ε+A*‖w‖ := by
  obtain ⟨A,hA,est⟩ := trial_perturbation g h hR hp
  refine ⟨A,hA,fun ε hε => ?_⟩
  filter_upwards [est ε hε] with n hn d hd s hs k w hk
  let y := monopoleResidual g h₀ 0 (G d.val,s)
  let p := trialPhase g n d.val
  have small := hn d hd s hs 0 w (fun x => rfl)
  change ‖y+j n k-velocity (j n) (e n) p ((j n).adjoint y+k+w)‖ ≤ _
  rw [add_right_comm ((j n).adjoint y) k w,velocity_penalty _ _ _ _ _ (connection_phase g n d.val k hk),
    add_sub_add_right_eq_sub]
  simpa only [add_zero,norm_zero] using small

/-- A single finite time slice of the actual based trajectory satisfies the
measured force estimate for its corrected velocity and its physical harmonic column. -/
theorem trajectory_force (n : ℕ) (ρ : ℝ → ℝ) (d : ℝ → C n) (z : ℝ → X n) (v k : C n) (t : ℝ)
    (hz : z t = scalar (trialPhaseOperator g n (d t)) v)
    (dx : HasDerivAt d (-tangent (trialPhaseOperator g n (d t)) v) t)
    {δ ε : ℝ} (mag : ∀ x i, |(field g k.val x).1 i| ≤ δ)
    (spin : ∀ x, (field g k.val x).2.1 = 0)
    (small : ‖monopoleResidual g h₀ 0 (G (d t).val,ρ t)+j n k-
      velocity (j n) (e n) (trialPhase g n (d t).val) v‖ ≤ ε) :
    MeasuredForce g (fun x => Extended.residual g h ρ (trajectoryField g h n d z) (t,x)) δ ε := by
  let y := monopoleResidual g h₀ 0 (G (d t).val,ρ t)
  let U := velocityDomain g n (d t) v
  let err := y+smoothAsLp g k.val-smoothAsLp g U
  have inc : j n k = smoothAsLp g k.val := physicalEquiv_coe g _
  have small' : ‖err‖ ≤ ε := by
    rw [inc,← velocityDomain_measured] at small
    exact small
  refine ⟨fun x => (field g k.val x).1,(field_smooth g k.val).continuous.fst,mag,err,small',?_⟩
  filter_upwards [Lp.coeFn_sub (y+smoothAsLp g k.val) (smoothAsLp g U),Lp.coeFn_add y (smoothAsLp g k.val),
    monopoleResidual_test g h₀ 0 (d t).val (ρ t),smoothAsLp_ae g k.val,smoothAsLp_ae g U] with x sub add res kk vel
  let Y := sliceResidual g (u := referenceConfig g h) 0 (field g (d t).val) (ρ t) x
  have point : fiberEquiv.symm (err x) = Y+field g k.val x-field g U x := by
    change y x = fiberEquiv Y at res
    change fiberEquiv.symm ((y+smoothAsLp g k.val-smoothAsLp g U) x) = _
    rw [sub,Pi.sub_apply,add,Pi.add_apply,res,kk,vel,← map_add,← map_sub,fiberEquiv.symm_apply_apply]
  have row := trajectory_defect_rows g h n ρ d z v t hz dx x
  rw [point,row.1,row.2]
  constructor
  · change (Y.1+(field g k.val x).1)-(field g U x).1 = (Y.1-(field g U x).1)+(field g k.val x).1
    abel
  · change Y.2.1+(field g k.val x).2.1-(field g U x).2.1 = Y.2.1-(field g U x).2.1
    rw [spin,add_zero]

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
