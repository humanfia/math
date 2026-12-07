-- Adapted from this LOT tree, o070/x0171 at deb4397, MarkedFamily.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.StabilizedFamily
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MarkedWall
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MarkedSelection

/-! The reference and sampled marked fibers of the calibrated finite family. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation Submission.Lib.IsolatedRampIndex.FiniteIsolation
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open InvariantMorse MorseIndex CappedProfile HarmonicWall StabilizedIndex Set
open scoped Manifold ContDiff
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

def physicalMorse (b : T n) (d : C n) : ℝ := SimultaneousMorse.correction b (e d)

theorem smooth_physicalMorse (b : T n) : ContDiff ℝ ∞ (physicalMorse g n b) :=
  SimultaneousMorse.smooth_correction.comp (contDiff_const.prodMk (e).contDiff)

theorem physicalMorse_rotate (b : T n) (z : ℂ) (hz : ‖z‖ = 1) (d : C n) :
    physicalMorse g n b (trialRotation g n z d) = physicalMorse g n b d := by
  unfold physicalMorse
  rw [coordinates_rotate,SimultaneousMorse.invariant b z hz]

def endpointForm : Option Q → OneForm I (M := M)
  | none => 0
  | some _ => h

def endpointCoupling : Option Q → ℝ
  | none => 1
  | some q => r q

def endpointTime : Option Q → unitInterval
  | none => 0
  | some q => sampleTime r hr q

def endpointOffset : Option Q → ℝ
  | none => 0
  | some q => referenceOffset g h (r q)

def markWeight (L η t : ℝ) : ℝ := η * Real.exp (L*(t-1))

theorem smooth_markWeight : ContDiff ℝ ∞ (markWeight L η) := by unfold markWeight; fun_prop

theorem positive_markWeight {η : ℝ} (pos : 0 < η) (t : ℝ) : 0 < markWeight L η t :=
  mul_pos pos (Real.exp_pos _)

variable {A R κ : ℝ} (p : Transition A R κ) (b : ℝ × Coeff (realModes g n) (complexModes g n)) {B : ℝ} (hB : 0 ≤ B)
  (N : Set (Lifted (spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock) n)))

def markedFamily : Family Q :=
  stabilizedFamily g h r hr L η n p (physicalMorse g n b) (smooth_physicalMorse g n b) hB N
    (markedGood (J := Option Q) g n (endpointForm (Q := Q) h) (endpointCoupling r) (markWeight L η) b)

local notation "P" => markedFamily g h r hr L η n p b hB N

theorem markedFamily_action (t : unitInterval) (j : Option Q) :
    (P).action L (t,endpointTime r hr j) = stabilized p
      (fun y => markBase g (endpointForm (Q := Q) h j) n (endpointCoupling r j) b (endpointOffset g h r j) y +
        markWeight L η t * markHeight g n y) (markHeight g n) := by
  cases j with
  | none =>
    change (P).action L (t,0) = _
    unfold markedFamily
    rw [stabilized_reference]
    congr 1
    funext y
    simp only [markBase,endpointForm,endpointCoupling,endpointOffset,markHeight,markWeight,physicalMorse,
      ContinuousLinearEquiv.apply_symm_apply,add_zero]
  | some q =>
    change (P).action L (t,(P).sample q) = _
    unfold markedFamily
    rw [stabilized_sample]
    congr 1
    funext y
    simp only [markBase,endpointForm,endpointCoupling,endpointOffset,markHeight,markWeight,physicalMorse,
      ContinuousLinearEquiv.apply_symm_apply]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
