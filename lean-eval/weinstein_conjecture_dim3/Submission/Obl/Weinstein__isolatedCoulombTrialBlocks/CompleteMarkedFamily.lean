import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CofinalMarkedIsolation
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.ObservedIsolatedWindow

/-! One common radius and cutoff for the six observations and native wall isolation. -/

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

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] {F : Finset ℚ} (hr : ∀ q : ↥F, 1 ≤ (q.val : ℝ))
local notation "rs" => (fun q : ↥F => ((Subtype.val q : ℚ) : ℝ))
local notation "H₀" => ‖couplingTest g‖^2 / 4

include hr in
theorem complete_marked_family :
    ∃ (S ref cost : ℝ) (ρ : ↥F → ↥F → ℝ → ℝ), 0 ≤ S ∧ 0 ≤ ref ∧ 1 ≤ cost ∧
      (∀ i j, Submission.Lib.FloerContinuationData.UnitRamp (rs i) (rs j) (ρ i j)) ∧
      ∀ (L V δ : ℝ) (N : ℝ → ℕ), 0 < L → 0 < V → 0 < δ → δ ≤ 1 →
        ∃ (U : ℝ) (n : ℕ) (P : Family ↥F), 0 ≤ U ∧ N U ≤ n ∧ P.Isolated L cost ∧
          BlockObservations g h ρ P L V ref cost S U δ n := by
  obtain ⟨S,hS,J,_,estimate⟩ := cofinal_mark_estimates g h rs hr
  obtain ⟨cost,hcost,D,isol⟩ := cofinal_marked_isolation g h rs hr
  have refPos : 0 < H₀ := div_pos (sq_pos_of_pos (contact_norm_pos g)) (by norm_num)
  refine ⟨S,H₀,cost,fun i j => blend (rs i) (rs j),hS,refPos.le,hcost,fun i j => unit_ramp _ _,?_⟩
  intro L V δ N hL hV hδ hδ₁
  let ξ := min 1 (sampleMagneticScale g hδ)
  have hξ : 0 < ξ := lt_min zero_lt_one (sampleMagneticScale_pos g hδ)
  let bound := max V (H₀+cost+1)+(J+|referenceOffset g 0 1|)
  obtain ⟨m⟩ := marked_wall_parameters (bound := bound) hL.le refPos hδ D.coe_nonneg hξ
  have weight : m.η ≤ 1 := by
    have : m.η ≤ ξ := by linarith only [m.magnetic_force,m.slope_pos]
    exact this.trans (min_le_left ..)
  obtain ⟨κ₀,hκ₀,wall⟩ := isol L m.η m.A m.R hL.le m.weight_pos.le weight m.high
  let κ := min κ₀ m.κ
  have pos : 0 < κ := lt_min hκ₀ m.slope_pos
  have small : κ ≤ m.κ := min_le_right ..
  have amp : 0 < m.A := by linarith only [m.high]
  obtain ⟨p⟩ := transition m.A m.R amp pos
  have force : m.η+4*κ ≤ m.η+4*m.κ := by linarith only [small]
  have rate : 5*m.A*κ+4*κ*D ≤ 5*m.A*m.κ+4*m.κ*D := by gcongr
  let m' : MarkedWallParameters L H₀ bound δ D ξ :=
    { m with
      κ := κ
      profile := p
      slope_pos := pos
      stationary_force := force.trans m.stationary_force
      magnetic_force := force.trans m.magnetic_force
      magnetic_rate := rate.trans m.magnetic_rate }
  obtain ⟨B₀,hB₀,finite⟩ := wall κ pos (min_le_left ..) p
  let B := max B₀ (centerRadius g)
  have center : centerRadius g ≤ B := le_max_right ..
  have mono : B₀ ≤ B := le_max_left ..
  let radius : ℝ≥0 := ⟨B,hB₀.trans mono⟩
  obtain ⟨U,hU,acc⟩ := estimate radius
  obtain ⟨τ,hτ,test⟩ := acc δ hδ hδ₁
  obtain ⟨k,P,hk,block,observed⟩ := choose_observed_isolated_window g h hr hL.le hV.le hδ D.coe_nonneg
    center m' (min_le_right ..) hτ test (eventually_atTop.mpr (finite B mono)) N
  exact ⟨U,k,P,hU,hk,block,observed⟩

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric
