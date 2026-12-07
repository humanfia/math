import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MarkedBlockSequence
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.NativeMorseControl

/-! A regular perturbation can shrink in the graph ball with full measured velocity control. -/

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
  

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "T" => (fun n : ℕ => ℝ × Coeff (realModes g n) (complexModes g n))

def sourceTolerance (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem sourceTolerance_pos (n : ℕ) : 0 < sourceTolerance n := by unfold sourceTolerance; positivity

theorem sourceTolerance_le (n : ℕ) : sourceTolerance n ≤ 1 := by
  change 1/((n:ℝ)+1) ≤ 1
  exact (div_le_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)

theorem sourceTolerance_tendsto : Tendsto sourceTolerance atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- This tolerance is chosen before the regular perturbation at each cutoff.
All perturbations small in the three stationary norms then have the stated
full-metric error and its Lipschitz bound. -/
theorem graph_morse_schedule (B : ℝ) :
    ∃ χ : ℕ → ℝ, (∀ n, 0 < χ n) ∧ Tendsto χ atTop (𝓝 0) ∧ (∀ n, χ n ≤ 1) ∧
      ∀ n (b : T n), smallOnGraph g n b B (χ n) →
        SmallNativeVelocity g n B (sourceTolerance n) (∇ (physicalMorse g n b)) := by
  have size (n : ℕ) := native_morse_tolerance g n B (sourceTolerance n) (sourceTolerance_pos n) (sourceTolerance_le n)
  let χ := fun n => min (size n).choose (sourceTolerance n)
  have pos (n : ℕ) : 0 < χ n := lt_min (size n).choose_spec.1 (sourceTolerance_pos n)
  have upper (n : ℕ) : χ n ≤ sourceTolerance n := min_le_right ..
  refine ⟨χ,pos,squeeze_zero (fun n => (pos n).le) upper sourceTolerance_tendsto,
    fun n => (upper n).trans (sourceTolerance_le n),fun n b sm => ?_⟩
  apply (size n).choose_spec.2 (∇ (physicalMorse g n b))
    ((smooth_gradient (smooth_physicalMorse g n b)).differentiable (by simp))
  intro d hd
  obtain ⟨_,grad,hess⟩ := sm d hd
  exact ⟨grad.trans (min_le_left ..),hess.trans (min_le_left ..)⟩

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric
