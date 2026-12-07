-- Adapted from this LOT tree, o070/x0171 at deb4397, ReferenceObservation.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.LowMarkObservation

/-! The reference point belongs to the literal graph block, has the required
calibrated action and parity, and exhausts its low fixed critical locus. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity (couplingTest)
open Submission.Lib.FiniteMorseApproximation Submission.Lib.IsolatedRampIndex.FiniteIsolation
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open Submission.Lib.CoulombTrialData Submission.Lib.MonopoleCurve
open InvariantMorse MorseIndex CappedProfile HarmonicWall StabilizedIndex Set
open scoped Manifold ContDiff Gradient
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

variable {A R κ : ℝ} (p : Transition A R κ)
  (b : ℝ × Coeff (realModes g n) (complexModes g n)) (B outer : ℝ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)

local notation "P" => markedFamily g h r hr L η n p b hB₀ (graphBlock g n B outer)
local notation "μ" => markWeight L η
local notation "e₀" => coordinates g n
local notation "s₀" => split (realModes g n) (complexModes g n)

def centerRadius : ℝ := ‖GraphHilbert.testGraph (CoulombGrading.reference g).op ((-(1/2:ℝ)) • couplingTest g)‖

theorem graph_origin {n : ℕ} (hn : 2 ≤ n) {B outer : ℝ} (raw : centerRadius g ≤ B) (ho : 1 ≤ outer) :
    markedOrigin g hn 1 ∈ wallCoordinates g n '' graphBlock g n B outer := by
  let d := fixedCenter g hn 1
  let z : Lifted (C n) := WithLp.toLp 2 (1,d)
  refine ⟨z,⟨raw,?_,by change (-2:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 2; norm_num⟩,?_⟩
  · change trialHeight g n d ≤ outer
    rwa [fixedCenter_height]
  · apply (split (realModes g n) (complexModes g n)).injective
    rw [origin_split,show split _ _ (wallCoordinates g n z) = _ from split_coordinates (coordinates g n) z]
    rfl

theorem marked_reference_point (hn : 2 ≤ n) (hA : 0 < A) (hR : 1 < R) (houter : 1 ≤ outer)
    (raw : centerRadius g ≤ B) (t : unitInterval) (pos : 0 < μ t)
    (small : μ t ≤ ‖couplingTest g‖^2/4) {V : ℝ} (hV : 0 ≤ V) :
    let i : Parameter := (t,0)
    let x := markedOrigin g hn 1
    (P).LowCritical L V i x ∧ x.2 = 0 ∧ |(P).action L i x| ≤ ‖couplingTest g‖^2/4 ∧
      (((P).referenceIndex : ℤ) - index ((P).action L i) x) % 2 = 0 := by
  intro i x
  let F := stabilized p (fun y => markBase g (0 : OneForm I (M := M)) n 1 b 0 y + μ t*markHeight g n y) (markHeight g n)
  have act : (P).action L i = F := markedFamily_action g h r hr L η n p b hB₀ _ t none
  have center : x ∈ (P).block := graph_origin g hn raw houter
  obtain ⟨crit,value,par⟩ := origin_data g 0 hn p hA hR 1 (μ t) pos b 0
  change F x = physicalAction g 0 n (1,fixedCenter g hn 1) + μ t + 0 at value
  obtain ⟨neg,ab⟩ := fixedCenter_reference_value g hn pos.le small
  have same : (P).action L i x = familyAction g 0 n (0,1,μ t) (fixedCenter g hn 1) := by
    rw [act,value]
    simp [familyAction,fixedCenter_height]
  refine ⟨⟨center,act ▸ crit,same ▸ neg.trans hV⟩,origin_fixed g hn 1,same ▸ ab,?_⟩
  rw [act]
  exact par

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
