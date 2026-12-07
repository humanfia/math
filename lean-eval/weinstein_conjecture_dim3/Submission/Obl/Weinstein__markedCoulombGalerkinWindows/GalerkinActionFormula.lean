-- Adapted from this LOT tree, o070/x0171 at deb4397, GalerkinActionFormula.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GalerkinSpatialCoordinates

/-! Identification of the native physical and calibrated Galerkin actions. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation Submission.Lib
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (onSmooth scalarBlock contactLinear connectionForm connection_components)
open MeasureTheory MorseIndex CappedProfile HarmonicWall ActionConfinement Set
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

set_option maxHeartbeats 1200000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M)) (n : ℕ)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S

theorem galerkin_translated_action (r : ℝ) (d : C n) :
    physicalAction g h n (r,d) = CoulombGalerkin.translatedAction g h r (field g d.val) := by
  rw [physical_action_integrals]
  let b := fun x => (field g d.val x).1
  have hel : pairing g (connectionForm g d.val) (frameExterior g.frame (connectionForm g d.val)) =
      ∫ x, ∑ j, g.frame.curl b x j * b x j ∂g.vol := by
    unfold pairing
    simp_rw [frame_magnetic_curl g.frame (frameExterior_derivative g.frame (connectionForm g d.val)),
      connection_components]
    exact integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun j _ => mul_comm _ _)
  rw [hel]
  unfold contactLinear
  rw [connection_components]
  rfl

theorem galerkin_offset (r : ℝ) : referenceOffset g h r = CoulombGalerkin.sampleOffset g h r := by
  unfold referenceOffset CoulombGalerkin.sampleOffset pairing
  simp_rw [frame_magnetic_curl g.frame (frameExterior_derivative g.frame h)]

theorem galerkin_base (F : Finset ℚ) (p : unitInterval) (d : C n) :
    let r := fun q : ↥F => (q.val : ℝ)
    familyAction g h n (interpolation p,coupling r p,0) d + sampleOffset g h r p =
      CoulombGalerkin.baseAction g h F p (field g d.val) := by
  intro r
  simp only [familyAction,zero_mul,add_zero,sampleOffset,galerkin_offset,galerkin_translated_action]
  rfl

theorem galerkin_step : CoulombGalerkin.step = CappedProfile.step := rfl

theorem galerkin_ramp (p q : ℝ) : CoulombGalerkin.ramp p q = CappedProfile.blend p q := rfl

def presentedWall {A R κ : ℝ} (p : Transition A R κ) : CoulombGalerkin.Wall A R κ :=
  ⟨p.outer,p.outer_gt,p.k,p.smooth,p.inner_eq,p.outer_eq,p.range,p.slope,p.curvature⟩

theorem presentedWall_potential {A R κ : ℝ} (p : Transition A R κ) (s h : ℝ) :
    (presentedWall p).potential s h = HarmonicWall.potential A (p.k h) s := rfl

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
