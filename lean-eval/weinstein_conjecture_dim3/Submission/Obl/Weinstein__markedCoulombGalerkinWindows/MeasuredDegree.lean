-- Adapted from this LOT tree, o070/x0171 at deb4397, MeasuredDegree.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialPhaseSlice
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.PhysicalSecondVariation
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialDegreeBand

/-! The degree interval for an equivariantly regular finite Hessian close to
the physical Hessian in the ordinary L² metric. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open Set Module MeasureTheory MorseIndex GaugeInertia
open scoped Manifold ContDiff RealInnerProductSpace Classical
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

private theorem index_ker {b c : ℕ} (f : State b c → ℝ) (hf : ContDiff ℝ ∞ f) (x : State b c)
    (reg : regularOrbit f x) (l : State b c →L[ℝ] ℝ) (detect : l (phase x) = 0 → l = 0) :
    index f x = sigNeg ((StabilizedIndex.hessianForm f x).restrict l.ker) := by
  by_cases hz : l (phase x) = 0
  · obtain rfl := detect hz
    rw [StabilizedIndex.index_eq_signature f x (StabilizedIndex.hessianForm f x) (fun _ => rfl)]
    let K := (0 : State b c →L[ℝ] ℝ).ker
    exact StabilizedIndex.signature_stabilized (LinearMap.id.codRestrict K (fun _ => rfl)) K.subtype
      (fun _ => le_rfl) (fun _ => rfl)
  · exact TrialSignature.index_phase_slice f hf x reg l hz

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "X" => fun n : ℕ => State (realModes g n) (complexModes g n)

/-- The ordinary negative index at the unperturbed reference, common to every marked fiber. -/
def referenceIndex (n : ℕ) : ℕ := sigNeg ((energy (D).op).restrict (C n))

theorem reference_dimension {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (r : ℝ) (n : ℕ) :
    (negativeDimension (columns g r u n) (shiftedForm g r u 0 0) : ℤ) = (referenceIndex g n : ℤ) := by
  have eqn := TrialColumns.compressed_dimension g hu r 0 0 (C n)
  rw [TrialColumns.columns_image g hu] at eqn
  simpa only [TrialForms.shiftedOperator,zero_smul,add_zero,TrialColumns.reference_eq,
    compression_count _ _ (D).symmetric,referenceIndex] using eqn

set_option maxHeartbeats 1600000 in
theorem degreeBand_of_hessian_bound (h : OneForm I (M := M)) {r : ℝ} (hr : 0 < r) (n : ℕ) (d : C n)
    (f : X n → ℝ) (hf : ContDiff ℝ ∞ f) (reg : regularOrbit f (coordinates g n d)) (δ : ℝ)
    (close : ∀ v : C n,
      |fderiv ℝ (fderiv ℝ f) (coordinates g n d) (coordinates g n v) (coordinates g n v) -
        fderiv ℝ (fderiv ℝ (fun w => physicalAction g h n (r,w))) d v v| ≤ δ * ‖v‖^2) :
    degreeBand g r (fieldConfig g h r d.val) n δ
      ((referenceIndex g n : ℤ) - (if (coordinates g n d).2 = 0 then 0 else 1) - index f (coordinates g n d)) := by
  let x := coordinates g n d
  let u := fieldConfig g h r d.val
  let hu := fieldConfig_smooth g h r d.val
  let l := phaseForm g h r n d
  let E := (stateColumn g n).comp l.ker.subtype
  let F := (field g).comp E
  let Q (σ : ℝ) := (energy (TrialForms.shiftedOperator g hu r 1 σ)).comp E
  have inj : Function.Injective F := (field_injective g).comp
    (Subtype.val_injective.comp ((coordinates g n).symm.injective.comp Subtype.val_injective))
  have val (σ : ℝ) (v : l.ker) : shiftedForm g r u 1 σ (F v) = Q σ v :=
    TrialForms.shifted_field g hu r 1 σ (E v)
  have Ieq := index_ker f hf x reg l (phaseForm_detects g h hr n d)
  let H := (StabilizedIndex.hessianForm f x).restrict l.ker
  have est (v : l.ker) : Q (-δ) v ≤ H v ∧ H v ≤ Q δ v := by
    let w := (coordinates g n).symm v.val
    have b := abs_le.mp (close w)
    have ew : coordinates g n w = v.val := (coordinates g n).apply_symm_apply _
    rw [ew] at b
    rw [← val,← val,show F v = field g w.val from rfl,physical_hessian_shift g h hr n d w,
      physical_hessian_shift g h hr n d w]
    change _ ≤ fderiv ℝ (fderiv ℝ f) x v.val v.val ∧ fderiv ℝ (fderiv ℝ f) x v.val v.val ≤ _
    dsimp only [x]
    constructor <;> linarith only [b.1,b.2]
  let ref : ℤ := (referenceIndex g n : ℤ) - (if x.2 = 0 then 0 else 1)
  have band := TrialInertia.relative_band F inj _ (phase_slice_image g h r n d)
    (shiftedForm g r u 1 (-δ)) (shiftedForm g r u 1 δ) (Q (-δ)) H (Q δ)
    (val (-δ)) (val δ) (fun v => (est v).1) (fun v => (est v).2) ref
  dsimp only [degreeBand]
  rw [reference_dimension g hu,← fieldConfig_fixed g h hr n d,Ieq]
  by_cases hs : (coordinates g n d).2 = 0 <;>
    simpa only [ref,x,u,H,hs,if_true,if_false] using band

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
