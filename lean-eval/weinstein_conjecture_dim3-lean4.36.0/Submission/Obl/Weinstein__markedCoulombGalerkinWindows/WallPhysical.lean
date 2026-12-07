-- Adapted from this LOT tree, o070/x0171 at deb4397, WallPhysical.lean.
-- Adapted from this LOT tree, o063/935a6ef at 935a6ef, WallPhysical.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SampledFlow
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallEvolution
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialRepresentation
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallCoordinates

/-! The stabilized physical Coulomb flows in the actual finite spectral windows. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open CappedProfile Set MeasureTheory MorseIndex HarmonicWall
open scoped Manifold ContDiff Topology RealInnerProductSpace Gradient NNReal
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "P" => unitInterval × unitInterval

/-- The actual coordinates of the augmented representation add one real dimension. -/
def wallCoordinates (n : ℕ) :
    Lifted (C n) ≃L[ℝ] Submission.Lib.FiniteMorseApproximation.State (realModes g n+1) (complexModes g n) :=
  augmentedCoordinates (coordinates g n)

variable {Q : Type*} [Fintype Q] (r : Q → ℝ) (L η : ℝ) (n : ℕ)
  {A R κ : ℝ} (p : Transition A R κ)
  (m : spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock) n → ℝ)
  (hm : ContDiff ℝ ∞ m) {B : ℝ} (hB : 0 ≤ B)

def correctedGradient (z : Driver × C n) : C n := familyGradient g h n z + ∇ m z.2

include hm in
theorem smooth_correctedGradient : ContDiff ℝ ∞ (correctedGradient g h n m) :=
  (smooth_familyGradient g h n).add ((smooth_gradient hm).comp contDiff_snd)

theorem smooth_trialHeight : ContDiff ℝ ∞ (trialHeight g n) :=
  HarmonicPenalty.smooth_height.comp (trialHarmonic g n).orthogonalProjectionOnto.contDiff

local notation "a₀" => coefficients r L η
local notation "v₀" => HarmonicWall.field p (trialPhaseOperator g n) (correctedGradient g h n m) (trialHeight g n)
  (harmonicGradient g n)
local notation "tr" => RegularizedFlow.truncated v₀ B hB

include hm in
/-- Complete continuation through every sample, with the Morse correction,
the proper harmonic penalty and the scalar wall present simultaneously. -/
def wallFamily : RegularizedFlow.DrivenFamily (fun i : P => fun x => tr (a₀ i,x))
    (fun i j t x => tr (blend (a₀ i) (a₀ j) t,x)) 1 := by
  apply Classical.choice
  obtain ⟨K,hK,bounds⟩ := blend_range a₀ (continuous_coefficients r L η)
  exact process p (trialPhaseOperator g n) (smooth_correctedGradient g h n m hm) (smooth_trialHeight g n)
    (smooth_harmonic g n) hB hK a₀ (fun i j => blend (a₀ i) (a₀ j))
    (blend_continuous _ (continuous_coefficients r L η)) bounds
    (fun i j _ => blend_left (a₀ i) (a₀ j)) (fun i j _ => blend_right (a₀ i) (a₀ j))
    (fun i => blend_diagonal (a₀ i))

local notation "U" => wallFamily g h r L η n p m hm hB

theorem wall_autonomous (i : P) (x : Lifted (C n)) :
    let F := liftedAction p (fun y => familyAction g h n (a₀ i) y + m y) (trialHeight g n)
    (fderiv ℝ F x = 0 → ∀ t, (U).flow i t x = x) ∧
    ∀ t, 0 < t → (∀ s ∈ Icc 0 t, ‖(U).flow i s x‖ ≤ B) →
      F ((U).flow i t x) ≤ F x ∧
      (F ((U).flow i t x) = F x → fderiv ℝ F x = 0) := by
  exact autonomous_tests p (trialPhaseOperator g n) (smooth_correctedGradient g h n m hm)
    (smooth_trialHeight g n) (smooth_harmonic g n) (fun q y => familyAction g h n q y + m y)
    (fun q v => correction_gradient (family_gradient g h n q v) (hm.differentiable (by simp) v))
    (gradient_trialHeight g n) hB a₀ (fun i j => blend (a₀ i) (a₀ j)) U i x

theorem wall_sample_ode (hr : ∀ q, 1 ≤ r q) (t : unitInterval) (i j : Q)
    (s : ℝ) (x : Lifted (C n)) (v : ℝ) :
    let path := fun u => ((U).ramps.ramp (t,sampleTime r hr i) (t,sampleTime r hr j)).evolve () s u x
    let b := (path v).snd
    let z := (path v).fst
    ‖path v‖ ≤ B →
      HasDerivAt (fun u => (path u).fst) (HarmonicWall.velocity A (p.k (trialHeight g n b)) z) v ∧
      HasDerivAt (fun u => (path u).snd) (-tangent (trialPhaseOperator g n b)
        (physicalGradient g h n (blend (r i) (r j) v,b) + (η*Real.exp (L*((t:ℝ)-1))) • harmonicGradient g n b
          + ∇ m b + ((z+2)*deriv p.k (trialHeight g n b)) • harmonicGradient g n b)) v := by
  intro path b z hx
  let q := blend (a₀ (t,sampleTime r hr i)) (a₀ (t,sampleTime r hr j)) v
  have du := (U).derivative (t,sampleTime r hr i) (t,sampleTime r hr j) s x v
  change HasDerivAt path (tr (q,path v)) v at du
  have eqn := inside_components p (trialPhaseOperator g n) (correctedGradient g h n m) (trialHeight g n)
    (harmonicGradient g n) q (path v) hB hx
  refine ⟨((WithLp.fstL 2 ℝ ℝ (C n)).hasFDerivAt.comp_hasDerivAt v du).congr_deriv eqn.1,
    ((WithLp.sndL 2 ℝ ℝ (C n)).hasFDerivAt.comp_hasDerivAt v du).congr_deriv ?_⟩
  change (tr (q,path v)).snd = _
  rw [eqn.2]
  simp only [q,blend_sample r L η hr,correctedGradient,sampled_gradient] <;> rfl

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
