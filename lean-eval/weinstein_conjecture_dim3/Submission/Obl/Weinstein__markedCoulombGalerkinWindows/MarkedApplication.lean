-- Adapted from this LOT tree, o070/x0171 at deb4397, MarkedApplication.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MarkedWallEquation
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MarkedOrigin
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedDegree
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GraphBlock

/-! Stationary measurements at low critical points of the augmented family. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation Submission.Lib.IsolatedRampIndex.FiniteIsolation
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open Submission.Lib.CoulombTrialData Submission.Lib.MonopoleCurve
open InvariantMorse MorseIndex CappedProfile HarmonicWall StabilizedIndex Set
open scoped Manifold ContDiff Gradient
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

set_option maxHeartbeats 1400000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))
  {Q : Type*} [Fintype Q] (r : Q → ℝ) (hr : ∀ q, 1 ≤ r q) (L η : ℝ) (n : ℕ)

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "e" => coordinates g n
local notation "w" => wallCoordinates g n
local notation "Ht" => trialHeight g n

local notation "T" => fun n : ℕ => ℝ × Coeff (realModes g n) (complexModes g n)

def MarkEstimate (r : ℝ) (n : ℕ) (B S U J τ δ : ℝ) : Prop :=
  ∀ (d q v : C n) (m : ℝ), ‖windowGraph g n d‖ ≤ B →
    (∀ x, (field g q.val x).2.1 = 0) → ‖q‖ ≤ Real.sqrt δ/4 → ‖v‖ ≤ τ → |m| ≤ τ →
    physicalGradient g h n (r,d)+q+v = 0 →
    let u := fieldConfig g h r d.val
    let val := physicalAction g h n (r,d)+referenceOffset g h r+m
    |val| ≤ J ∧ |val - criticalValue g h r u| ≤ δ ∧
      ∀ i, degreeBand g r u n δ i → StationaryTrial g h r S U δ n u i

omit [T2Space M] [CompactSpace M] [BorelSpace M] [I.Boundaryless] [Fintype Q] in
theorem endpoint_offset_distance (j : Option Q) :
    |endpointOffset g h r j - referenceOffset g (endpointForm h j) (endpointCoupling r j)| ≤
      |referenceOffset g (0 : OneForm I (M := M)) 1| := by
  cases j with
  | none => simp [endpointOffset,endpointCoupling,endpointForm]
  | some q => simp [endpointOffset,endpointCoupling,endpointForm]

omit [Fintype Q] in
theorem unmarked_form_value (j : Option Q) (b : T n) (d : C n) :
    markBase g (endpointForm h j) n (endpointCoupling r j) b (endpointOffset g h r j) (e d) =
      physicalAction g (endpointForm h j) n (endpointCoupling r j,d) +
        referenceOffset g (endpointForm h j) (endpointCoupling r j) + physicalMorse g n b d +
        (endpointOffset g h r j - referenceOffset g (endpointForm h j) (endpointCoupling r j)) := by
  simp only [markBase,ContinuousLinearEquiv.symm_apply_apply,physicalMorse]
  ring

theorem unmarked_corrected_band (h : OneForm I (M := M)) {r : ℝ} (hr : 0 < r)
    (n : ℕ) (μ δ : ℝ) (b : T n) (d : C n) (reg : regularOrbit (correctedMark g h n r μ b) (coordinates g n d))
    (hsmall : 2*|μ| + ‖fderiv ℝ (∇ (physicalMorse g n b)) d‖ ≤ δ) :
    degreeBand g r (fieldConfig g h r d.val) n δ
      ((referenceIndex g n : ℤ) - (if (coordinates g n d).2 = 0 then 0 else 1) - index (correctedMark g h n r μ b) (coordinates g n d)) := by
  apply corrected_degree g h hr n d _ (smooth_correctedMark g h n r μ b) reg (physicalMorse g n b)
    (smooth_physicalMorse g n b) μ δ 0 _ hsmall
  intro y
  simp [correctedMark,markedAction,physicalMorse]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
