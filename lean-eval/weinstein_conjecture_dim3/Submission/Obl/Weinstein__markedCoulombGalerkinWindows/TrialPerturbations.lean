-- Adapted from this LOT tree, o070/x0171 at deb4397, TrialPerturbations.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, TrialPerturbations.lean.
-- Adapted from this LOT tree, o060/x0156 at 97ddc20, TrialPerturbations.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialVelocity

/-! # Residual and kinetic estimates with general small finite perturbations -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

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

/-- One uniform multiplier works for the unrestricted small perturbation on a
graph ball. The connection-only penalty retains multiplier one. -/
theorem trial_perturbation {R : ℝ} (hR : 0 ≤ R) {P : Set ℝ} (hp : IsCompact P) :
    ∃ A ≥ (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ d : C n, ‖G₀ d.val‖ ≤ R → ∀ s ∈ P,
      ∀ k w : C n, (∀ x, (field g k.val x).2.1 = 0) →
      let y := monopoleResidual g h₀ 0 (G d.val,s)
      ‖y-velocity (j n) (e n) (trialPhase g n d.val) ((j n).adjoint y+k+w)‖ ≤ ε+‖k‖+A*‖w‖ := by
  obtain ⟨B,hB,hb⟩ := trial_phase_bound g hR
  refine ⟨1+(1+2*B)*B,by positivity,fun ε he => ?_⟩
  filter_upwards [penalized_trial_velocity g h hR hp he] with n hn d hd s hs k w hk
  dsimp only
  let p := trialPhase g n d.val
  have b : ‖p‖ ≤ B := hb n d.val hd
  have bound : ‖velocity (j n) (e n) p w‖ ≤ (1+(1+2*B)*B)*‖w‖ :=
    (velocity_bound (j n) (e n) p (window_contraction g _) (window_contraction g _) w).trans (by gcongr)
  rw [velocity_add,sub_add_eq_sub_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hn d hd s hs k hk).2 bound)

/-- On cofinal windows the physical kinetic energy is bounded by a relative
factor times the exact finite action loss. This estimate has no time-length
error and it applies to the entire perturbed gradient, of any size. -/
theorem trial_kinetic_factor (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : C n, ‖G₀ d.val‖ ≤ R → ∀ v : C n,
      let p := trialPhase g n d.val
      let ζ := scalar ((j n).adjoint.comp p) v
      ‖velocity (j n) (e n) p v‖^2 ≤ (1+ε^2)*(‖v‖^2+‖ζ‖^2) := by
  filter_upwards [trial_phase_tail g R he] with n hn d hd v
  let p := trialPhase g n d.val
  let L := (j n).adjoint.comp p
  let ζ := scalar L v
  let tail := p-(j n).comp L
  have op : ‖tail‖ ≤ ε := hn d.val hd
  have sq := pow_le_pow_left₀ (norm_nonneg (tail ζ))
    ((tail.le_opNorm ζ).trans (mul_le_mul_of_nonneg_right op (norm_nonneg ζ))) 2
  change ‖velocity (j n) (e n) p v‖^2 ≤ (1+ε^2)*(‖v‖^2+‖ζ‖^2)
  rw [trial_kinetic g n d v]
  change ‖v‖^2 + ‖ζ‖^2 + ‖tail ζ‖^2 ≤ _
  nlinarith only [sq,mul_nonneg (sq_nonneg ε) (sq_nonneg ‖v‖)]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
