import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MarkedProfileCompactness

/-! The literal bounded-level crossing field on a cofinal sequence of regular marked families. -/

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

local notation "CoeffAt" => (fun n : ℕ => ℝ × Coeff (realModes g n) (complexModes g n))

variable [ConnectedSpace M] {F₀ : Finset ℚ} (hr : ∀ q : ↥F₀, 1 ≤ (q.val : ℝ))
  {L η a₀ radius κ : ℝ} (p : Transition a₀ radius κ) (B outer : ℝ)
local notation "rs" => (fun q : ↥F₀ => ((Subtype.val q : ℚ) : ℝ))

set_option maxHeartbeats 2200000 in
theorem choose_crossing_tolerances {δ : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hη : 0 < η) (hA : 0 ≤ a₀) (hk : κ ≤ sampleMagneticScale g hδ) (hμ : η ≤ sampleMagneticScale g hδ) :
    ∃ χ : ℕ → ℝ, (∀ n, 0 < χ n) ∧ Tendsto χ atTop (𝓝 0) ∧ ∀ b : ∀ n, CoeffAt n,
      (∀ᶠ n in atTop, smallOnGraph g n (b n) B (χ n)) → ∀ reference cost : ℝ, ∀ᶠ n in atTop,
      crossingObservation g h (fun i j => blend (rs i) (rs j))
        (markedBlockFamily g h rs hr L η n p (b n) B outer) L reference cost δ := by
  obtain ⟨χ,pos,vanish,_,control⟩ := graph_morse_schedule g B
  refine ⟨χ,pos,vanish,fun b small reference cost => ?_⟩
  apply cofinal_marked_crossings g h hr p b B outer hδ hB hL hη hk hμ vanish small _ reference cost
  intro i j cut hc _ sm clock init stay
  exact compact_marked_samples g h rs hr L η p B outer i j cut (fun n => b (cut n)) clock init hA hc hB
    (fun n => control _ _ (sm n)) stay

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric
