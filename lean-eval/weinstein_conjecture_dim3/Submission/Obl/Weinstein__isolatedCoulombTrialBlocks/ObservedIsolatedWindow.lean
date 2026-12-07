import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CofinalObservationSequence

/-! Pick one common isolated and fully observed window past any supplied cutoff. -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity (couplingTest)
open Submission.Lib.FiniteMorseApproximation Submission.Lib.IsolatedRampIndex.FiniteIsolation
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open Submission.Lib.CoulombTrialData Submission.Lib.MonopoleCurve
open Filter MeasureTheory InvariantMorse MorseIndex CappedProfile HarmonicWall Set
open scoped Manifold ContDiff Gradient NNReal Topology
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex

set_option maxHeartbeats 1800000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M)) 

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "T" => (fun n : ℕ => ℝ × Coeff (realModes g n) (complexModes g n))

variable [ConnectedSpace M] {F : Finset ℚ} (hr : ∀ q : ↥F, 1 ≤ (q.val : ℝ))
local notation "rs" => (fun q : ↥F => ((Subtype.val q : ℚ) : ℝ))
local notation "H₀" => ‖couplingTest g‖^2 / 4

set_option maxHeartbeats 2200000 in
theorem choose_observed_isolated_window {L V cost S B U J δ D ξ : ℝ} (hL : 0 ≤ L) (hV : 0 ≤ V)
    (hδ : 0 < δ) (hD : 0 ≤ D) (raw : centerRadius g ≤ B)
    (p : MarkedWallParameters L H₀ (max V (H₀+cost+1)+(J+|referenceOffset g 0 1|)) δ D ξ)
    (cap : ξ ≤ sampleMagneticScale g hδ) {τ : ℝ} (hτ : 0 < τ) (est : ∀ᶠ n : ℕ in atTop, ∀ j : Option ↥F,
      MarkEstimate g (endpointForm h j) (endpointCoupling rs j) n B S U J τ δ)
    (iso : ∀ᶠ n : ℕ in atTop, ∃ ε > (0:ℝ), ∀ b : T n, smallOnGraph g n b B ε →
      (markedBlockFamily g h rs hr L p.η n p.profile b B (p.profile.outer+D)).Isolated L cost)
    (N : ℝ → ℕ) : ∃ (k : ℕ) (P : Family ↥F), N U ≤ k ∧ P.Isolated L cost ∧
      BlockObservations g h (fun i j => blend (rs i) (rs j)) P L V H₀ cost S U δ k := by
  classical
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp iso
  let ε := fun n => if hn : n₀ ≤ n then (hn₀ n hn).choose else 1
  have pos (n : ℕ) : 0 < ε n := by
    by_cases hn : n₀ ≤ n
    · simpa only [ε,dif_pos hn] using (hn₀ n hn).choose_spec.1
    · simp only [ε,dif_neg hn,zero_lt_one]
  obtain ⟨b,small,observed⟩ := cofinal_observation_sequence g h hr hL hV hδ hD raw p cap hτ est ε pos
  obtain ⟨k,lower,large,hn,obs⟩ := (eventually_ge_atTop (N U)).and
    ((eventually_ge_atTop 2).and ((eventually_ge_atTop n₀).and observed)) |>.exists
  have sm := small k large
  simp only [ε,dif_pos hn] at sm
  exact ⟨k,_,lower,(hn₀ k hn).choose_spec.2 (b k) sm,obs⟩

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric
