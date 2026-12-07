-- Adapted from this LOT tree, o070/x0171 at deb4397, SampledFlow.lean.
-- Adapted from this LOT tree, o063/935a6ef at 935a6ef, SampledFlow.lean.
-- Adapted from this LOT tree, o060/x0156 at 4daffe9, SampledFlow.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SampleDrivers
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.PenalizedAction
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedDescent

/-! # The actual finite Coulomb flows on the parameter square and sampled ramps -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open CappedProfile Set MeasureTheory MorseIndex
open scoped Manifold ContDiff Topology RealInnerProductSpace Gradient NNReal
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))
  {Q : Type*} [Fintype Q] (r : Q → ℝ) (L η : ℝ) (n : ℕ) {R : ℝ} (hR : 0 ≤ R)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "P" => unitInterval × unitInterval
local notation "a₀" => coefficients r L η
local notation "field₀" => downward (trialPhaseOperator g n) (familyGradient g h n)
local notation "tr" => RegularizedFlow.truncated field₀ R hR

/-- The square of physical coefficients gives one choice of complete time maps.
These same time maps solve the actual corrected equations inside the chosen ball. -/
def sampledFamily : RegularizedFlow.DrivenFamily (fun p : P => fun x => tr (a₀ p,x))
    (fun p q t x => tr (blend (a₀ p) (a₀ q) t,x)) 1 := by
  apply Classical.choice
  obtain ⟨K,hK,range⟩ := blend_range a₀ (continuous_coefficients r L η)
  exact (physical_family g h n hR hK a₀ (fun p q => blend (a₀ p) (a₀ q))
    (blend_continuous _ (continuous_coefficients r L η)) range
    (fun p q _ => blend_left (a₀ p) (a₀ q)) (fun p q _ => blend_right (a₀ p) (a₀ q))
    (fun p => blend_diagonal (a₀ p)))

local notation "U" => sampledFamily g h r L η n hR

private theorem spatial_lipschitz (p : P) :
    ∃ k : ℝ≥0, LipschitzWith k (fun x : C n => tr (a₀ p,x)) := by
  obtain ⟨k,_,bounds⟩ := RegularizedFlow.truncated_bounds
    (smooth_downward (trialPhaseOperator g n) (smooth_familyGradient g h n)) hR (isCompact_singleton (x := a₀ p))
  exact ⟨k,(bounds _ rfl).1⟩

theorem sample_resting (p : P) (x : C n) (crit : fderiv ℝ (familyAction g h n (a₀ p)) x = 0) (t : ℝ) :
    (U).flow p t x = x := by
  obtain ⟨k,hk⟩ := spatial_lipschitz g h r L η n hR p
  apply (U).resting p k hk _ t
  change RegularizedFlow.cutoff R hR x • -tangent _ (familyGradient g h n (a₀ p,x)) = 0
  rw [(gradient_zero_iff (family_gradient g h n (a₀ p) x)).mp crit]
  simp [tangent,scalar]

theorem sample_descent (p : P) (x : C n) {t : ℝ} (ht : 0 < t)
    (bound : ∀ s ∈ Icc 0 t, ‖(U).flow p s x‖ ≤ R) :
    familyAction g h n (a₀ p) ((U).flow p t x) ≤ familyAction g h n (a₀ p) x ∧
      (familyAction g h n (a₀ p) ((U).flow p t x) = familyAction g h n (a₀ p) x →
        fderiv ℝ (familyAction g h n (a₀ p)) x = 0) := by
  obtain ⟨k,hk⟩ := spatial_lipschitz g h r L η n hR p
  apply strict_descent U p _ _ (trialPhaseOperator g n) (family_gradient g h n (a₀ p)) k hk
    {x : C n | ‖x‖ ≤ R} _ ht bound
  intro y hy
  change RegularizedFlow.cutoff R hR y • _ = _
  rw [RegularizedFlow.cutoff_one hR hy,one_smul]
  rfl

theorem blend_sample (hr : ∀ q, 1 ≤ r q) (t : unitInterval) (p q : Q) (u : ℝ) :
    blend (a₀ (t,sampleTime r hr p)) (a₀ (t,sampleTime r hr q)) u =
      (1,blend (r p) (r q) u,η*Real.exp (L*((t:ℝ)-1))) := by
  rw [sample_coefficients,sample_coefficients]
  apply Prod.ext
  · change (1-step u)*1+step u*1 = (1:ℝ)
    ring
  · apply Prod.ext
    · rfl
    · change (1-step u)*(η*Real.exp (L*((t:ℝ)-1)))+step u*(η*Real.exp (L*((t:ℝ)-1))) = _
      ring

/-- On every ordered sample leg the field uses the fixed bounded-speed unit
ramp between the two true couplings and the original perturbation throughout. -/
theorem sample_derivative (hr : ∀ q, 1 ≤ r q) (t : unitInterval) (p q : Q)
    (s : ℝ) (x : C n) (u : ℝ) :
    let c := fun z => (((U).ramps.ramp (t,sampleTime r hr p) (t,sampleTime r hr q)).evolve () s z x)
    ‖c u‖ ≤ R → HasDerivAt c (-tangent (trialPhaseOperator g n (c u))
      (physicalGradient g h n (blend (r p) (r q) u,c u) +
        (η*Real.exp (L*((t:ℝ)-1))) • harmonicGradient g n (c u))) u := by
  intro c bc
  have du := (U).derivative (t,sampleTime r hr p) (t,sampleTime r hr q) s x u
  apply du.congr_deriv
  change RegularizedFlow.cutoff R hR (c u) • -tangent _ (familyGradient g h n (_,c u)) = _
  rw [RegularizedFlow.cutoff_one hR bc,one_smul,blend_sample r L η hr t p q u,sampled_gradient]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
