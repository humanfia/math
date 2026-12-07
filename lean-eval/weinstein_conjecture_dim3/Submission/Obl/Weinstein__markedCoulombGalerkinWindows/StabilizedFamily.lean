-- Adapted from this LOT tree, o070/x0171 at deb4397, StabilizedFamily.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallPhysical
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MeasuredAction
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MeasuredDegree
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoordinateIsolation

/-! The finite family on the scalar stabilization of the physical Coulomb window. -/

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

variable {A R κ : ℝ} (p : Transition A R κ) (m : spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock) n → ℝ) (hm : ContDiff ℝ ∞ m)
  {B : ℝ} (hB : 0 ≤ B) (N : Set (Lifted (spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock) n))) (good : Set unitInterval)

def wallBase (j : unitInterval) : Lifted (C n) → ℝ :=
  liftedAction (V := C n) p (fun d => familyAction g h n (interpolation j,coupling r j,0) d + m d +
    sampleOffset g h r j) Ht

def wallHeight (x : Lifted (C n)) : ℝ := η * Ht x.snd

local notation "U" => wallFamily g h r L η n p m hm hB

def stabilizedFamily : Family Q :=
  FlowCoordinates.family (V := Lifted (C n)) (b := realModes g n + 1) (c := complexModes g n) w (referenceIndex g n) (sampleTime r hr) (wallBase g h r n p m)
    (wallHeight g η n) N (U).flow (U).ramps good

local notation "P" => stabilizedFamily g h r hr L η n p m hm hB N good

/-- The measured action is the corrected physical action plus the scalar
potential and the common continuous sample normalization. -/
theorem stabilized_action (i : Parameter) :
    (P).action L i = stabilized p
      (fun y => familyAction g h n (coefficients r L η i) ((e).symm y) + m ((e).symm y) +
        sampleOffset g h r i.2) (Ht ∘ (e).symm) := by
  let f := fun d : C n => familyAction g h n (coefficients r L η i) d + m d + sampleOffset g h r i.2
  have eqn := coordinates_action e p f Ht
  change (P).action L i = stabilized p (f ∘ (e).symm) (Ht ∘ (e).symm)
  rw [← eqn]
  funext y
  obtain ⟨x,rfl⟩ := (w).surjective y
  change (P).action L i (w x) = liftedAction p f Ht ((w).symm (w x))
  rw [(w).symm_apply_apply]
  unfold stabilizedFamily
  rw [FlowCoordinates.coordinate_action]
  unfold FlowCoordinates.action wallBase wallHeight liftedAction f CappedProfile.coefficients familyAction
  ring

theorem stabilized_reference (t : unitInterval) :
    (P).action L (t,0) = stabilized p
      (fun y => physicalAction g 0 n (1,(e).symm y) + m ((e).symm y) +
        (η*Real.exp (L*((t:ℝ)-1))) * Ht ((e).symm y)) (Ht ∘ (e).symm) := by
  rw [stabilized_action,reference_coefficients,sampleOffset_zero]
  congr 1
  funext y
  simp only [familyAction,sub_zero,one_mul,zero_mul,add_zero]
  ring

theorem stabilized_sample (t : unitInterval) (q : Q) :
    (P).action L (t,(P).sample q) = stabilized p
      (fun y => physicalAction g h n (r q,(e).symm y) + m ((e).symm y) + referenceOffset g h (r q) +
        (η*Real.exp (L*((t:ℝ)-1))) * Ht ((e).symm y)) (Ht ∘ (e).symm) := by
  change (P).action L (t,sampleTime r hr q) = _
  rw [stabilized_action,sample_coefficients r hr,sampleOffset_value g h r hr]
  congr 1
  funext y
  simp only [familyAction,sub_self,one_mul,zero_mul,zero_add]
  ring

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
