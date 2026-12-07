-- Adapted from this LOT tree, o070/x0171 at deb4397, CorrectedDegree.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MeasuredDegree
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.PenalizedAction
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FixedRegularity
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SmallHessian

/-! Passage from a small physical Morse correction and a small harmonic
coefficient to the literal degree interval of the stationary trial. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedBlocks
open Module MorseIndex
open scoped Manifold ContDiff RealInnerProductSpace Classical Gradient
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem hessian_sum_value (f h m : V → ℝ) (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hm : ContDiff ℝ ∞ m) (μ c : ℝ) (d v : V) :
    Hess (fun y => f y + μ*h y + m y + c) d v v = Hess f d v v + μ*Hess h d v v + Hess m d v v := by
  let F := fun y => f y+μ*h y
  have hF : ContDiff ℝ ∞ F := hf.add (contDiff_const.mul hh)
  have last : fderiv ℝ (fun y => F y + m y + c) = fderiv ℝ (fun y => F y + m y) :=
    by funext y; simp only [fderiv_add_const]
  have add := FixedRegularity.hessian_add_mul F m hF hm 1 d
  simp only [one_mul,one_smul] at add
  have height := FixedRegularity.hessian_add_mul f h hf hh μ d
  change fderiv ℝ (fderiv ℝ (fun y => F y+m y+c)) d v v = _
  rw [last]
  change Hess (fun y => F y+m y) d v v = _
  rw [add]
  change Hess F d v v + Hess m d v v = _
  rw [show Hess F d = _ from height]
  rfl

private theorem coordinate_hessian_value (f : W → ℝ) (hf : ContDiff ℝ ∞ f) (e : V →L[ℝ] W) (d v : V) :
    Hess f (e d) (e v) (e v) = Hess (fun z => f (e z)) d v v := by
  have h := hessian_affine f hf e 0 d
  simp only [zero_add] at h
  exact (congrArg (fun form : V →L[ℝ] V →L[ℝ] ℝ => form v v) h).symm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "X" => fun n : ℕ => State (realModes g n) (complexModes g n)

set_option maxHeartbeats 1600000 in
theorem corrected_degree (h : OneForm I (M := M)) {r : ℝ} (hr : 0 < r) (n : ℕ) (d : C n)
    (f : X n → ℝ) (hf : ContDiff ℝ ∞ f) (reg : regularOrbit f (coordinates g n d))
    (m : C n → ℝ) (hm : ContDiff ℝ ∞ m) (μ δ offset : ℝ)
    (values : ∀ y, f (coordinates g n y) = physicalAction g h n (r,y) + μ*trialHeight g n y + m y + offset)
    (small : 2*|μ| + ‖fderiv ℝ (∇ m) d‖ ≤ δ) :
    degreeBand g r (fieldConfig g h r d.val) n δ
      ((referenceIndex g n : ℤ) - (if (coordinates g n d).2 = 0 then 0 else 1) - index f (coordinates g n d)) := by
  apply degreeBand_of_hessian_bound g h hr n d f hf reg δ
  intro v
  let F := fun y => physicalAction g h n (r,y)
  let Ht := trialHeight g n
  have hF : ContDiff ℝ ∞ F := (smooth_physicalAction g h n).comp (contDiff_const.prodMk contDiff_id)
  have hH : ContDiff ℝ ∞ Ht := HarmonicPenalty.smooth_height.comp (trialHarmonic g n).orthogonalProjectionOnto.contDiff
  have eqn := coordinate_hessian_value f hf (coordinates g n).toContinuousLinearMap d v
  change Hess f (coordinates g n d) (coordinates g n v) (coordinates g n v) =
    Hess (fun z => f (coordinates g n z)) d v v at eqn
  rw [funext values,hessian_sum_value F Ht m hF hH hm μ offset d v] at eqn
  change |Hess f (coordinates g n d) (coordinates g n v) (coordinates g n v) - Hess F d v v| ≤ _
  rw [eqn,show Hess F d v v + μ*Hess Ht d v v + Hess m d v v - Hess F d v v =
    μ*Hess Ht d v v + Hess m d v v by ring]
  have hrad : |Hess Ht d v v| ≤ 2 * ‖v‖^2 := projection_height_bound (trialHarmonic g n) d v
  calc
    _ ≤ |μ*Hess Ht d v v| + |Hess m d v v| := abs_add_le ..
    _ ≤ |μ| *(2*‖v‖^2) + ‖fderiv ℝ (∇ m) d‖ * ‖v‖^2 := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hrad (abs_nonneg μ)) (gradient_hessian_bound m hm d v)
    _ = (2*|μ| + ‖fderiv ℝ (∇ m) d‖) * ‖v‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right small (sq_nonneg _)

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
