-- Adapted from this LOT tree, o070/x0183 at fb27250, PhysicalFamily.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, PhysicalFamily.lean.
-- Adapted from this LOT tree, o060/x0156 at 97ddc20, PhysicalFamily.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.RotationDynamics
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialRepresentation
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FiniteFamilyCoordinates

/-! # The sampled physical Coulomb flow as a finite Morse family -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation Submission.Lib.IsolatedRampIndex.FiniteIsolation
open CappedProfile Set MeasureTheory MorseIndex
open scoped Manifold ContDiff Topology RealInnerProductSpace Gradient
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))
  {Q : Type*} [Fintype Q] (r : Q → ℝ) (hr : ∀ q, 1 ≤ r q) (L η : ℝ) (n : ℕ) {R : ℝ} (hR : 0 ≤ R)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "e" => coordinates g n
local notation "U" => sampledFamily g h r L η n hR
local notation "a₀" => coefficients r L η

variable (i₀ : ℕ) (N : Set (spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock) n)) (good : Set unitInterval) (offset : unitInterval → ℝ)

def unpenalized (p : unitInterval) (x : C n) : ℝ :=
  familyAction g h n (interpolation p,coupling r p,0) x + offset p

/-- The adjustable offset supplies the origin of the physical action on each
fiber. It affects the action values but has zero spatial derivative. -/
def nativeFamily : Family Q := by
  let φ : Parameter → Flow ℝ (C n) := (U).flow
  let ramps : RampFamily φ 1 := (U).ramps
  exact FlowCoordinates.family (V := C n) (b := realModes g n) (c := complexModes g n)
    e i₀ (sampleTime r hr) (unpenalized g h r n offset) (fun x => η * trialHeight g n x) N φ ramps good

local notation "P" => nativeFamily g h r hr L η n hR i₀ N good offset

theorem native_action (p : Parameter) (x : C n) :
    (P).action L p (e x) = familyAction g h n (a₀ p) x+offset p.2 := by
  unfold nativeFamily
  rw [FlowCoordinates.coordinate_action]
  unfold FlowCoordinates.action unpenalized familyAction CappedProfile.coefficients
  ring

theorem native_critical (p : Parameter) (x : C n) :
    critical ((P).action L p) (e x) ↔ fderiv ℝ (familyAction g h n (a₀ p)) x = 0 := by
  let A := fun w : C n => familyAction g h n (a₀ p) w + offset p.2
  have eqn : (P).action L p = A ∘ (e).symm := by
    funext y
    obtain ⟨w,rfl⟩ := (e).surjective y
    change (P).action L p (e w) = A ((e).symm (e w))
    rw [native_action,(e).symm_apply_apply]
  have d := (family_gradient g h n (a₀ p) x).hasFDerivAt
  have dA : HasFDerivAt A _ x := d.add_const (offset p.2)
  change fderiv ℝ ((P).action L p) (e x) = 0 ↔ _
  rw [eqn]
  exact (FlowCoordinates.critical_comp e dA.differentiableAt).trans (by rw [dA.fderiv,d.fderiv])

theorem native_base_cont (ho : Continuous offset) : Continuous (Function.uncurry (P).base) := by
  have coeff : Continuous (fun p : unitInterval => (interpolation p,coupling r p,(0:ℝ))) := by
    unfold interpolation coupling; fun_prop
  exact ((smooth_familyAction g h n).continuous.comp
    ((coeff.comp continuous_fst).prodMk ((e).symm.continuous.comp continuous_snd))).add (ho.comp continuous_fst)

theorem native_base_smooth (p : unitInterval) : ContDiff ℝ ∞ ((P).base p) :=
  ((smooth_familyAction g h n).comp (contDiff_const.prodMk (e).symm.contDiff)).add contDiff_const

theorem native_height_smooth : ContDiff ℝ ∞ (P).height :=
  contDiff_const.mul ((HarmonicPenalty.smooth_height.comp (trialHarmonic g n).orthogonalProjectionOnto.contDiff).comp
    (e).symm.contDiff)

theorem native_action_invariant (p : Parameter) {z : ℂ} (hz : ‖z‖ = 1) (y : (P).Space) :
    (P).action L p (rotate z y) = (P).action L p y := by
  obtain ⟨x,rfl⟩ := (e).surjective y
  let u := trialRotation g n z x
  have eqn : familyAction g h n (a₀ p) u = familyAction g h n (a₀ p) x :=
    familyAction_rotate g h n z (unit_star hz) (a₀ p) x
  calc
    _ = (P).action L p (e u) := congrArg ((P).action L p) (coordinates_rotate g n z x).symm
    _ = familyAction g h n (a₀ p) u+offset p.2 := native_action g h r hr L η n hR i₀ N good offset p u
    _ = familyAction g h n (a₀ p) x+offset p.2 := congrArg (· + offset p.2) eqn
    _ = _ := (native_action g h r hr L η n hR i₀ N good offset p x).symm

theorem native_equivariant (p q : Parameter) (s t : ℝ) {z : ℂ} (hz : ‖z‖ = 1) (y : (P).Space) :
    ((P).ramps.ramp p q).evolve () s t (rotate z y) = rotate z (((P).ramps.ramp p q).evolve () s t y) := by
  obtain ⟨x,rfl⟩ := (e).surjective y
  erw [← coordinates_rotate g n z x]
  change e (((U).ramps.ramp p q).evolve () s t ((e).symm (e (trialRotation g n z x)))) =
    rotate z (e (((U).ramps.ramp p q).evolve () s t ((e).symm (e x))))
  rw [(e).symm_apply_apply,(e).symm_apply_apply,← coordinates_rotate]
  exact congrArg e (sampled_rotation g h r L η n hR z (unit_star hz) p q s t x)

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
