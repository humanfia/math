import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MarkedSampleLimit
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CrossingCutoff

/-! One cutoff controls all bounded crossings of the chosen marked family. -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (referenceConfig reference_solves onSmooth scalarBlock connectionForm)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Filter MeasureTheory UniformSpace HessianGradient MorseIndex Set
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "F" => physicalEquiv g
local notation "h₀" => And.left (reference_solves g h)
local notation "g₀" => And.left (reference_solves g 0)
local notation "G₀" => GraphHilbert.testGraph (operator g g₀ 0 1)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)
local notation "C" => spatialSpace D S

local notation "X" => exactSpace D S
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open ReferenceFlow
open CorrectedInterior ReferenceFlow.Picard
open Submission.Obl.Weinstein__expandingSlabGainApproximation

open Submission.Lib.MonopoleActionArcs Submission.Lib.SpinorFrame
open Submission.Lib.CoulombTrialData
open scoped Interval
local notation "A" => operator g h₀ 0 1
local notation "A₀" => operator g g₀ 0 1

open InvariantMorse CappedProfile HarmonicWall Submission.Lib.FiniteMorseApproximation
open scoped Gradient


/-- A local strong graph limit of smooth spatial trajectories, including the
signed exact component of the physical residual used for the temporal lift. -/
def SampleGraphLimit (ρ : ℝ → ℝ) (cut : ℕ → ℕ) (d : ∀ n, ℝ → C (cut n)) : Prop :=
  ∃ (φ : ℕ → ℕ) (y : C(ℝ,GraphHilbert.Space A₀)) (u f : ℝ → Domain g),
    StrictMono φ ∧
    (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n s => G₀ (d (φ n) s).val) y atTop K) ∧
    (∀ t, G₀ (u t) = y t) ∧
    TimePath.Smooth I (fun q : ℝ × M => field g (u q.1) q.2) ∧
    TimePath.Smooth I (fun q : ℝ × M => field g (f q.1) q.2) ∧
    ∀ s, smoothAsLp g (A₀ (f s)) = -exactProjection g (monopoleResidual g h₀ 0 (G (u s),ρ s))

def sampleMagneticScale {δ : ℝ} (hδ : 0 < δ) : ℝ := (wall_magnetic_scale g hδ).choose

theorem sampleMagneticScale_pos {δ : ℝ} (hδ : 0 < δ) : 0 < sampleMagneticScale g hδ :=
  (wall_magnetic_scale g hδ).choose_spec.1

variable {F₀ : Finset ℚ} (hr : ∀ q : ↥F₀, 1 ≤ (q.val : ℝ))
  {L η a₀ radius κ : ℝ} (p : Transition a₀ radius κ)
  (b : ∀ n, markCoefficients g n) (B outer : ℝ)

local notation "rs" => (fun q : ↥F₀ => ((Subtype.val q : ℚ) : ℝ))
local notation "family" => (fun n => markedBlockFamily g h rs hr L η n p (b n) B outer)
local notation "γ" => markedSamplePath g h rs hr L η p B

set_option maxHeartbeats 3000000 in
theorem cofinal_marked_crossings {δ : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) (hL : 0 ≤ L) (hη : 0 < η)
    (hk : κ ≤ sampleMagneticScale g hδ) (hμ : η ≤ sampleMagneticScale g hδ)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 0)) (sm : ∀ᶠ n in atTop, smallOnGraph g n (b n) B (τ n))
    (compact : ∀ i j (cut : ℕ → ℕ), Tendsto cut atTop atTop → (∀ n, 2 ≤ cut n) →
      (∀ n, smallOnGraph g (cut n) (b (cut n)) B (τ (cut n))) →
      ∀ (clock : ℕ → unitInterval) (init : ∀ n, Lifted (spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock) (cut n))),
      (∀ n s, γ (cut n) (b (cut n)) (clock n) i j (init n) s ∈ graphBlock g (cut n) B outer) →
      SampleGraphLimit g h (blend (rs i) (rs j)) cut
        (fun n s => (γ (cut n) (b (cut n)) (clock n) i j (init n) s).snd))
    (reference cost : ℝ) :
    ∀ᶠ n in atTop, crossingObservation g h (fun i j => blend (rs i) (rs j)) (family n) L reference cost δ := by
  let cross := fun (n : ℕ) (i j : ↥F₀) (l v : ℝ) =>
    2 ≤ n ∧ smallOnGraph g n (b n) B (τ n) ∧
    ∃ (t : unitInterval) (init : Lifted (C n)), (family n).Crosses L t i j l v (wallCoordinates g n init)
  have limits (i j : ↥F₀) (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
      (lo hi : ℕ → ℝ) (l v : ℝ)
      (seq : ∀ n, |lo n| ≤ reference+cost+2 ∧ |hi n| ≤ reference+cost+2 ∧ cross (cut n) i j (lo n) (hi n))
      (hl : Tendsto lo atTop (𝓝 l)) (hv : Tendsto hi atTop (𝓝 v)) :
      ForcedCrossing g h (blend (rs i) (rs j)) δ l v := by
    choose clock init trajectory using fun n => (seq n).2.2.2.2
    have stay (n : ℕ) (s : ℝ) : γ (cut n) (b (cut n)) (clock n) i j (init n) s ∈
        graphBlock g (cut n) B outer :=
      (stabilized_crossing_levels g h rs hr L η (cut n) p (physicalMorse g (cut n) (b (cut n)))
        (smooth_physicalMorse g (cut n) (b (cut n))) (graphCut_nonneg B) (graphBlock g (cut n) B outer)
        (markedGood (J := Option ↥F₀) g (cut n) (endpointForm (Q := ↥F₀) h) (endpointCoupling rs) (markWeight L η) (b (cut n))) (clock n) i j (lo n) (hi n) (init n) (trajectory n)).1 s
    obtain ⟨φ,y,u,f,mono,cv,core,su,sf,col⟩ := compact i j cut hc (fun n => (seq n).2.2.1)
      (fun n => (seq n).2.2.2.1) clock init stay
    have cofinal := hc.comp mono.tendsto_atTop
    apply forced_of_marked_sample_limit g h rs hr L η p B outer i j (cut ∘ φ) (fun n => b (cut (φ n)))
      (clock ∘ φ) (fun n => init (φ n)) cofinal hB hL hη _ (hτ.comp cofinal)
      (fun n => (seq (φ n)).2.2.2.1) (hl.comp mono.tendsto_atTop) (hv.comp mono.tendsto_atTop)
      (fun n => trajectory (φ n)) y cv u f core su sf col
    intro n d μ s bound interval
    exact (wall_magnetic_scale g hδ).choose_spec.2 p hk n d μ s (bound.trans hμ) interval
  have one := forced_cutoff g h (fun i j => blend (rs i) (rs j)) (reference+cost+2) hδ cross limits
  filter_upwards [eventually_ge_atTop 2,sm,one] with n hn small good
  intro t _ i j l v x hl hv crossing
  obtain ⟨init,rfl⟩ := (wallCoordinates g n).surjective x
  exact good i j l v hl hv ⟨hn,small,t,init,crossing⟩

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric
