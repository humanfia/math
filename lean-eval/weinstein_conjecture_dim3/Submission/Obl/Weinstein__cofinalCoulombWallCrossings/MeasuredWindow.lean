-- Adapted from this LOT tree, o070/x0183 at fb27250, MeasuredWindow.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, MeasuredWindow.lean.
-- Adapted from this LOT tree, o060/x0156 at b60acfb, MeasuredWindow.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SampleTrajectory
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialPerturbations

/-! # Uniform physical measurements on increasing trial windows -/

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
open scoped Topology
local notation "g₀" => And.left (reference_solves g 0)
local notation "G₀" => GraphHilbert.testGraph (operator g g₀ 0 1)

/-- On one cofinal set of windows the realized physical residual and kinetic
energy are simultaneously controlled for every harmonic coefficient. -/
theorem measured_window {B : ℝ} (hB : 0 ≤ B) {J : Set ℝ} (hJ : IsCompact J)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : C n, ‖G₀ d.val‖ ≤ B → ∀ s ∈ J, ∀ μ : ℝ,
      let v := physicalGradient g h n (s,d) + μ • harmonicGradient g n d
      let z := scalar (trialPhaseOperator g n d) v
      ‖monopoleResidual g h₀ 0 (G d.val,s)-smoothAsLp g (velocityDomain g n d v)‖ ≤ ε+|μ| ∧
      ‖velocityDomain g n d v‖^2 ≤ (1+ε^2)*(‖v‖^2+‖z‖^2) := by
  filter_upwards [penalized_trial_velocity g h hB hJ hε,trial_kinetic_factor g B hε] with n hr hk d bd s hs μ
  let k := μ • harmonicGradient g n d
  let v := physicalGradient g h n (s,d)+k
  have spin (x : M) : (field g k.val x).2.1 = 0 := by
    change μ • (field g (harmonicGradient g n d).val x).2.1 = 0
    rw [harmonic_spinor,smul_zero]
  have small : ‖k‖ ≤ |μ| := by
    change ‖μ • harmonicGradient g n d‖ ≤ |μ|
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (harmonic_norm g n d) (abs_nonneg μ)).trans_eq (mul_one _)
  constructor
  · rw [velocityDomain_measured]
    exact (hr d bd s hs k spin).2.trans (add_le_add le_rfl small)
  · rw [← norm_smoothAsLp g (velocityDomain g n d v),velocityDomain_measured]
    exact hk d bd v

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
