-- Adapted from this LOT tree, o070/x0171 at deb4397, WallFamilyRotation.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.StabilizedFamily
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallSymmetry
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.RotationDynamics

/-! Equivariance of the capped two-time maps on the scalar stabilization. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation Submission.Lib.IsolatedRampIndex.FiniteIsolation
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open MorseIndex CappedProfile HarmonicWall StabilizedIndex Set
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

variable {A R κ : ℝ} (p : Transition A R κ) (m : spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock) n → ℝ) (hm : ContDiff ℝ ∞ m)
  {B : ℝ} (hB : 0 ≤ B) (N : Set (Lifted (spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock) n))) (good : Set unitInterval)

local notation "U" => wallFamily g h r L η n p m hm hB

theorem wallCoordinates_rotate (z : ℂ) (hz : ‖z‖ = 1) (x : Lifted (C n)) :
    w (liftCircle (trialCircle g n z (unit_star hz)) x) = rotate z (w x) := by
  apply (split (realModes g n) (complexModes g n)).injective
  rw [split_rotate]
  change split _ _ (augmentedCoordinates e _) = _
  rw [split_coordinates,show split _ _ (w x) = _ from split_coordinates e x]
  exact Prod.ext rfl (coordinates_rotate g n z x.snd)

theorem wall_ramp_rotation (mi : ∀ z : ℂ, ‖z‖ = 1 → ∀ d, m (trialRotation g n z d) = m d)
    (i j : Parameter) (s t : ℝ) (z : ℂ) (hz : ‖z‖ = 1) (x : Lifted (C n)) :
    let T := liftCircle (trialCircle g n z (unit_star hz))
    ((U).ramps.ramp i j).evolve () s t (T x) = T (((U).ramps.ramp i j).evolve () s t x) := by
  intro T
  let a₀ := CappedProfile.coefficients r L η
  obtain ⟨K,hK,inc⟩ := blend_range a₀ (continuous_coefficients r L η)
  have vf := smooth_field p (trialPhaseOperator g n) (smooth_correctedGradient g h n m hm)
    (smooth_trialHeight g n) (smooth_harmonic g n)
  obtain ⟨k,_,bounds⟩ := RegularizedFlow.truncated_bounds vf hB hK
  apply (U).equivariant i j k (fun u => (bounds _ (inc i j u)).1)
    T.toContinuousLinearEquiv.toContinuousLinearMap _ s t x
  intro u y
  let J := trialCircle g n z (unit_star hz)
  have mg (v : C n) : ∇ m (J v) = J (∇ m v) :=
    invariant_gradient J (hm.differentiable (by simp)) (mi z hz) v
  have cg (q : Driver) (v : C n) : correctedGradient g h n m (q,J v) = J (correctedGradient g h n m (q,v)) := by
    unfold correctedGradient
    rw [show familyGradient g h n (q,J v) = _ from familyGradient_rotate g h n z (unit_star hz) q v,mg,map_add]
  exact lifted_field_equivariant p J (trialPhaseOperator g n) (correctedGradient g h n m) Ht (harmonicGradient g n)
    (trialPhaseOperator_rotate g n z (unit_star hz)) cg (trialHeight_rotate g n z (unit_star hz))
    (harmonicGradient_rotate g n z (unit_star hz)) hB (blend (a₀ i) (a₀ j) u) y

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
