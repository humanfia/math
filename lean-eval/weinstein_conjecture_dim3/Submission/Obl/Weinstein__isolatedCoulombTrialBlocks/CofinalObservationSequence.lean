import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CofinalMarkedCrossings

/-! The stationary and crossing observations on one sequence, with an independent isolation tolerance. -/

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

private theorem smallOnGraph_mono {n : ℕ} {b : T n} {B ε η : ℝ} (hε : ε ≤ η)
    (sm : smallOnGraph g n b B ε) : smallOnGraph g n b B η := by
  intro d hd
  obtain ⟨v,grad,hess⟩ := sm d hd
  exact ⟨v.trans hε,grad.trans hε,hess.trans hε⟩

set_option maxHeartbeats 2500000 in
theorem cofinal_observation_sequence {L V cost S B U J δ D ξ : ℝ} (hL : 0 ≤ L) (hV : 0 ≤ V)
    (hδ : 0 < δ) (hD : 0 ≤ D) (raw : centerRadius g ≤ B)
    (p : MarkedWallParameters L H₀ (max V (H₀+cost+1)+(J+|referenceOffset g 0 1|)) δ D ξ)
    (cap : ξ ≤ sampleMagneticScale g hδ) {τ : ℝ} (hτ : 0 < τ) (est : ∀ᶠ n : ℕ in atTop, ∀ j : Option ↥F,
      MarkEstimate g (endpointForm h j) (endpointCoupling rs j) n B S U J τ δ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    ∃ b : ∀ n, T n, (∀ n ≥ 2, smallOnGraph g n (b n) B (ε n)) ∧
      ∀ᶠ n : ℕ in atTop,
        let P := markedBlockFamily g h rs hr L p.η n p.profile (b n) B (p.profile.outer+D)
        BlockObservations g h (fun i j => blend (rs i) (rs j)) P L V H₀ cost S U δ n := by
  have hB : 0 ≤ B := (norm_nonneg _).trans raw
  obtain ⟨χ,hχ,lim,observe⟩ := choose_crossing_tolerances g h hr p.profile B (p.profile.outer+D) hδ hB hL
    p.weight_pos (by linarith only [p.high]) (by linarith only [p.magnetic_force,p.weight_pos,p.slope_pos,cap])
    (by linarith only [p.magnetic_force,p.slope_pos,cap])
  obtain ⟨b,chosen⟩ := regular_block_sequence g h rs (L := L) p.weight_pos B (fun n => min (χ n) (ε n))
    (fun n => lt_min (hχ n) (hε n))
  have small : ∀ᶠ n : ℕ in atTop, smallOnGraph g n (b n) B (χ n) :=
    (eventually_ge_atTop 2).mono fun n hn => smallOnGraph_mono g (min_le_left ..) (chosen n hn).1
  have full := (eventually_ge_atTop 2).mono fun n hn => (chosen n hn).2
  refine ⟨b,fun n hn => smallOnGraph_mono g (min_le_right ..) (chosen n hn).1,?_⟩
  filter_upwards [cofinal_observations g h hr hL hV hδ hD raw p (fun i j => blend (rs i) (rs j))
    b χ lim small full hτ est,observe b small H₀ cost] with n stationary crossing
  exact stationary crossing

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric
