-- Adapted from this LOT tree, o070/x0171 at deb4397, MarkedObservations.lean.
import Submission.Lib.CoulombGalerkin
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.ReferenceObservation

/-! Assembly of all five stationary tests on one finite marked family. -/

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
open MeasureTheory
open InvariantMorse MorseIndex CappedProfile HarmonicWall StabilizedIndex Set
open scoped Manifold ContDiff Gradient
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

set_option maxHeartbeats 1400000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))
  {F : Finset ℚ} (hr : ∀ q : ↥F, 1 ≤ (q.val : ℝ)) (L η : ℝ) (n : ℕ)
  {A R κ : ℝ} (p : Transition A R κ) (b : ℝ × Coeff (realModes g n) (complexModes g n))
  (B outer : ℝ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)

local notation "rs" => (fun q : ↥F => ((Subtype.val q : ℚ) : ℝ))
local notation "P" => markedFamily g h rs hr L η n p b hB₀ (graphBlock g n B outer)
local notation "μ" => markWeight L η
local notation "H₀" => ‖couplingTest g‖^2/4
local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)

set_option maxHeartbeats 2500000 in
theorem marked_stationary (hn : 2 ≤ n) {S U J V cost δ ε τ μ₀ : ℝ}
    (hA : 0 < A) (hR : 1 < R) (houter : 1 ≤ outer) (raw : centerRadius g ≤ B)
    (hV : 0 ≤ V) (hμ₀ : 0 < μ₀) (weight : ∀ t : unitInterval, μ₀ ≤ μ t)
    (innerBound : max V (H₀+cost+1) + (J+|referenceOffset g 0 1|) < μ₀*R)
    (upperBound : max V (H₀+cost+1) + (J+|referenceOffset g 0 1|) < 4*A/3)
    (force : ∀ t : unitInterval, |μ t| + 4*κ ≤ Real.sqrt δ/4)
    (hess : ∀ t : unitInterval, 2*|μ t| + ε ≤ δ)
    (referenceWeight : ∀ t : unitInterval, μ t ≤ H₀)
    (small : ∀ d : C n, ‖windowGraph g n d‖ ≤ B →
      |physicalMorse g n b d| ≤ τ ∧ ‖∇ (physicalMorse g n b) d‖ ≤ τ ∧
      ‖fderiv ℝ (∇ (physicalMorse g n b)) d‖ ≤ ε)
    (accuracy : ∀ j : Option ↥F, MarkEstimate g (endpointForm h j) (endpointCoupling rs j) n B S U J τ δ)
    (full : ∀ᵐ t : ℝ, ∀ ht : t ∈ Icc (0:ℝ) 1, (⟨t,ht⟩ : unitInterval) ∈ (P).good)
    : Submission.Lib.CoulombGalerkin.Marked g h P L V H₀ cost S U δ n := by
  let V' := max V (H₀+cost+1)
  have liftLow {i : Parameter} {x : (P).Space} (lo : (P).LowCritical L V i x) : (P).LowCritical L V' i x :=
    ⟨lo.1,lo.2.1,lo.2.2.trans (le_max_left ..)⟩
  let observe := fun (j : Option ↥F) (t : unitInterval) (ht : t ∈ (P).good) =>
    low_mark_observation g h rs hr L η n p b B outer hB₀ hn j t ht hA hμ₀ (weight t)
      innerBound upperBound (force t) (hess t) small (accuracy j)
  refine ⟨full,?_,?_,?_,?_⟩
  · intro t ht u mark x lo
    rcases mark with rfl | ⟨j,rfl⟩
    · exact (observe none t ht x (liftLow lo)).1
    · exact (observe (some j) t ht x (liftLow lo)).1
  · intro t ht
    let x := markedOrigin g hn 1
    obtain ⟨lo,fix,ab,par⟩ := marked_reference_point g h rs hr L η n p b B outer hB₀ hn hA hR houter raw
      t (hμ₀.trans_le (weight t)) (referenceWeight t) hV
    refine ⟨x,lo,fix,ab,?_,par⟩
    exact fun y ly fixed => (observe none t ht y (liftLow ly)).2.1 fixed
  · intro t ht x lo
    obtain ⟨u,fix,trial,_⟩ := (observe none t ht x (liftLow lo)).2.2
    exact ⟨u,fix,trial⟩
  · intro t ht q x lo
    obtain ⟨u,fix,trial,value⟩ := (observe (some q) t ht x lo).2.2
    refine ⟨u,fix,trial,?_⟩
    change |(P).base (sampleTime rs hr q) x - criticalValue g h ((q.val : ℚ) : ℝ) u| ≤ δ
    simpa only [endpointForm,endpointCoupling,endpointTime,endpointOffset,sub_self,add_zero] using value

set_option maxHeartbeats 2500000 in
theorem marked_observations (hn : 2 ≤ n) (ρ : ↥F → ↥F → ℝ → ℝ) {S U J V cost δ ε τ μ₀ : ℝ}
    (hA : 0 < A) (hR : 1 < R) (houter : 1 ≤ outer) (raw : centerRadius g ≤ B)
    (hV : 0 ≤ V) (hμ₀ : 0 < μ₀) (weight : ∀ t : unitInterval, μ₀ ≤ μ t)
    (innerBound : max V (H₀+cost+1) + (J+|referenceOffset g 0 1|) < μ₀*R)
    (upperBound : max V (H₀+cost+1) + (J+|referenceOffset g 0 1|) < 4*A/3)
    (force : ∀ t : unitInterval, |μ t| + 4*κ ≤ Real.sqrt δ/4)
    (hess : ∀ t : unitInterval, 2*|μ t| + ε ≤ δ)
    (referenceWeight : ∀ t : unitInterval, μ t ≤ H₀)
    (small : ∀ d : C n, ‖windowGraph g n d‖ ≤ B →
      |physicalMorse g n b d| ≤ τ ∧ ‖∇ (physicalMorse g n b) d‖ ≤ τ ∧
      ‖fderiv ℝ (∇ (physicalMorse g n b)) d‖ ≤ ε)
    (accuracy : ∀ j : Option ↥F, MarkEstimate g (endpointForm h j) (endpointCoupling rs j) n B S U J τ δ)
    (full : ∀ᵐ t : ℝ, ∀ ht : t ∈ Icc (0:ℝ) 1, (⟨t,ht⟩ : unitInterval) ∈ (P).good)
    (cross : ∀ t ∈ (P).good, ∀ i j l v y, |l| ≤ H₀+cost+2 → |v| ≤ H₀+cost+2 →
      (P).Crosses L t i j l v y → ForcedCrossing g h (ρ i j) δ (l+δ) (v-δ)) :
    BlockObservations g h ρ P L V H₀ cost S U δ n := by
  have marks := marked_stationary g h hr L η n p b B outer hB₀ hn hA hR houter raw hV hμ₀ weight
    innerBound upperBound force hess referenceWeight small accuracy full
  exact ⟨marks.full_measure,marks.regular,marks.reference,marks.unit_trial,marks.sample_trial,cross⟩

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
