import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.StabilizedFamily
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.WallSampleTrajectory

/-! Physical action levels on the entire two collars of the stabilized sample family. -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation Submission.Lib.IsolatedRampIndex.FiniteIsolation
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open MorseIndex CappedProfile HarmonicWall StabilizedIndex Set
open scoped Manifold ContDiff
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex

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

local notation "P" => stabilizedFamily g h r hr L η n p m hm hB N good
local notation "U" => wallFamily g h r L η n p m hm hB

theorem stabilized_sample_value (t : unitInterval) (q : Q) (x : Lifted (C n)) :
    (P).action L (t,(P).sample q) (w x) =
      wallCrossValue g h p n m (η*Real.exp (L*((t:ℝ)-1))) (r q) x := by
  change (P).action L (t,sampleTime r hr q) (w x) = _
  rw [stabilized_action,sample_coefficients r hr,sampleOffset_value g h r hr]
  let f := fun d : C n =>
    familyAction g h n (1,r q,η*Real.exp (L*((t:ℝ)-1))) d + m d + referenceOffset g h (r q)
  change stabilized p (f ∘ (e).symm) (Ht ∘ (e).symm) (w x) = _
  rw [← coordinates_action (e) p f Ht]
  change liftedAction p f Ht ((w).symm (w x)) = _
  rw [(w).symm_apply_apply]
  unfold f wallCrossValue liftedAction rampAction
  ring

theorem stabilized_crossing_levels (t : unitInterval) (i j : Q) (l v : ℝ) (x : Lifted (C n)) :
    let μ := η*Real.exp (L*((t:ℝ)-1))
    let ρ := blend (r i) (r j)
    let γ := wallSamplePath g h p n m hm r hr L η hB t i j x
    (P).Crosses L t i j l v (w x) →
      (∀ s, γ s ∈ N) ∧
      (∀ s ≤ 0, wallCrossValue g h p n m μ (ρ s) (γ s) ≤ l) ∧
      ∀ s ≥ 1, v ≤ wallCrossValue g h p n m μ (ρ s) (γ s) := by
  intro μ ρ γ cross
  let i' : Parameter := (t,(P).sample i)
  let j' : Parameter := (t,(P).sample j)
  have path (s : ℝ) : ((P).ramps.ramp i' j').evolve () 0 s (w x) = w (γ s) := by
    change w (((U).ramps.ramp i' j').evolve () 0 s ((w).symm (w x))) =
      w (((U).ramps.ramp i' j').evolve () 0 s x)
    rw [(w).symm_apply_apply]
  refine ⟨fun s => ?_,fun s hs => ?_,fun s hs => ?_⟩
  · have stay : ((P).ramps.ramp i' j').evolve () 0 s (w x) ∈ (P).block := cross.1 s
    rw [path] at stay
    exact (w).injective.mem_set_image.mp stay
  · have low : (P).action L i' (((P).ramps.ramp i' j').evolve () 0 s (w x)) ≤ l := cross.2.1 s hs
    rw [path,stabilized_sample_value] at low
    simpa only [ρ,blend_left _ _ hs] using low
  · have high : v ≤ (P).action L j' (((P).ramps.ramp i' j').evolve () 0 s (w x)) := cross.2.2 s hs
    rw [path,stabilized_sample_value] at high
    simpa only [ρ,blend_right _ _ hs] using high

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric
