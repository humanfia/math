-- Adapted from this LOT tree, o070/x0171 at deb4397, CofinalMarkEstimates.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MarkedApplication
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.StationaryAccuracy

/-! Uniform constants and cofinal estimates on all marked physical fibers. -/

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
open Filter MeasureTheory
open InvariantMorse MorseIndex CappedProfile HarmonicWall StabilizedIndex Set
open scoped Manifold ContDiff Gradient NNReal Topology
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

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]

include hr in
theorem cofinal_mark_estimates :
    ∃ S ≥ (0:ℝ), ∃ J ≥ (0:ℝ), ∀ B : ℝ≥0, ∃ U ≥ (0:ℝ), ∀ δ > (0:ℝ), δ ≤ 1 →
      ∃ τ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ j : Option Q,
        MarkEstimate g (endpointForm h j) (endpointCoupling r j) n B S U J τ δ := by
  let rmax := 1 + width r
  have ref : 1 ≤ rmax := le_add_of_nonneg_right (width_pos r).le
  have bounds (j : Option Q) : 1 ≤ endpointCoupling r j ∧ endpointCoupling r j ≤ rmax := by
    cases j with
    | none => exact ⟨le_rfl,ref⟩
    | some q =>
      change 1 ≤ r q ∧ r q ≤ 1+width r
      exact ⟨hr q,by linarith only [sample_bound r q]⟩
  obtain ⟨S,hS,J,hJ,est⟩ := marked_accuracy g h rmax
  refine ⟨S,hS,J,hJ,fun B => ?_⟩
  obtain ⟨U,hU,hu⟩ := est B
  refine ⟨U,hU,fun δ hδ small => ?_⟩
  obtain ⟨τ,hτ,accurate⟩ := hu δ hδ small
  refine ⟨τ,hτ,?_⟩
  filter_upwards [accurate] with n good j d q v m graph pure hq hv hm crit
  have mark : endpointForm h j = 0 ∨ endpointForm h j = h := by cases j <;> simp [endpointForm]
  exact good (endpointForm h j) mark d q v m (endpointCoupling r j) (bounds j).1 (bounds j).2
    graph pure hq hv hm crit

omit [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] in
theorem choose_physical_window {n : ℕ} (hn : 2 ≤ n) (hη : 0 < η) {B ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ × Coeff (realModes g n) (complexModes g n),
      (∀ d : C n, ‖windowGraph g n d‖ ≤ B → |physicalMorse g n b d| ≤ ε ∧
        ‖∇ (physicalMorse g n b) d‖ ≤ ε ∧ ‖fderiv ℝ (∇ (physicalMorse g n b)) d‖ ≤ ε) ∧
      ∀ᵐ t : ℝ, ∀ ht : t ∈ Icc (0:ℝ) 1, (⟨t,ht⟩ : unitInterval) ∈
        markedGood g n (endpointForm (Q := Q) h) (endpointCoupling r) (markWeight L η) b := by
  obtain ⟨b,bounds,good⟩ := choose_marked g hn (endpointForm (Q := Q) h) (endpointCoupling r)
    (markWeight L η) (smooth_markWeight L η) (positive_markWeight L hη)
    (isCompact_closedBall (0 : C n) B) hε
  refine ⟨b,fun d hd => ?_,good⟩
  have inc : d ∈ Metric.closedBall (0 : C n) B := by simpa using (windowGraph_dominates g n d).trans hd
  obtain ⟨mv,mg,mH⟩ := bounds d inc
  exact ⟨mv.le,mg.le,mH.le⟩

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
