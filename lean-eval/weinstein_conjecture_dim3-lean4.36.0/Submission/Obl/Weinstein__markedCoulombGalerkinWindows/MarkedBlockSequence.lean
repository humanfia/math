-- Adapted from this LOT tree, o070/x0171 at deb4397, MarkedBlockSequence.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CofinalMarkEstimates
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MarkedObservations
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MarkedBlockParameters

/-! A common sequence of regular finite families on a fixed graph block. -/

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
open Filter MeasureTheory InvariantMorse MorseIndex CappedProfile HarmonicWall Set
open scoped Manifold ContDiff Gradient NNReal Topology
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

set_option maxHeartbeats 1800000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M)) {Q : Type*} [Fintype Q] (r : Q → ℝ) (hr : ∀ q, 1 ≤ r q)

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "T" => (fun n : ℕ => ℝ × Coeff (realModes g n) (complexModes g n))

theorem graphCut_nonneg (B : ℝ) : 0 ≤ |B|+2 := by positivity

def markedBlockFamily (L η : ℝ) (n : ℕ) {A R κ : ℝ} (p : Transition A R κ) (b : T n) (B outer : ℝ) :
    Family Q :=
  markedFamily g h r hr L η n p b (graphCut_nonneg B) (graphBlock g n B outer)

def smallOnGraph (n : ℕ) (b : T n) (B ε : ℝ) : Prop :=
  ∀ d : C n, ‖windowGraph g n d‖ ≤ B → |physicalMorse g n b d| ≤ ε ∧
    ‖∇ (physicalMorse g n b) d‖ ≤ ε ∧ ‖fderiv ℝ (∇ (physicalMorse g n b)) d‖ ≤ ε

theorem regular_block_sequence {L η : ℝ} (hη : 0 < η) (B : ℝ) (χ : ℕ → ℝ) (hχ : ∀ n, 0 < χ n) :
    ∃ b : ∀ n, T n, ∀ n ≥ 2, smallOnGraph g n (b n) B (χ n) ∧
      ∀ᵐ t : ℝ, ∀ ht : t ∈ Icc (0:ℝ) 1, (⟨t,ht⟩ : unitInterval) ∈
        markedGood g n (endpointForm (Q := Q) h) (endpointCoupling r) (markWeight L η) (b n) := by
  classical
  have choose (n : ℕ) (hn : 2 ≤ n) := choose_physical_window g h r L η hn hη (B := B) (hχ n)
  let b (n : ℕ) : T n := if hn : 2 ≤ n then (choose n hn).choose else 0
  refine ⟨b,fun n hn => ?_⟩
  simpa only [b,dite_eq_left hn,smallOnGraph] using (choose n hn).choose_spec

variable {F : Finset ℚ} (hrF : ∀ q : ↥F, 1 ≤ (q.val : ℝ))
local notation "rs" => (fun q : ↥F => ((Subtype.val q : ℚ) : ℝ))
local notation "H₀" => ‖couplingTest g‖^2/4

def crossingObservation (ρ : ↥F → ↥F → ℝ → ℝ) (P : Family ↥F) (L reference cost δ : ℝ) : Prop :=
  ∀ t ∈ P.good, ∀ i j l v y, |l| ≤ reference+cost+2 → |v| ≤ reference+cost+2 →
    P.Crosses L t i j l v y → ForcedCrossing g h (ρ i j) δ (l+δ) (v-δ)

theorem cofinal_observations {L V cost S B U J δ D ξ : ℝ} (hL : 0 ≤ L) (hV : 0 ≤ V)
    (hδ : 0 < δ) (hD : 0 ≤ D) (raw : centerRadius g ≤ B)
    (p : MarkedWallParameters L H₀ (max V (H₀+cost+1) + (J+|referenceOffset g 0 1|)) δ D ξ)
    (ρ : ↥F → ↥F → ℝ → ℝ) (b : ∀ n, T n) (χ : ℕ → ℝ) (vanish : Tendsto χ atTop (𝓝 0))
    (small : ∀ᶠ n in atTop, smallOnGraph g n (b n) B (χ n))
    (full : ∀ᶠ n in atTop, ∀ᵐ t : ℝ, ∀ ht : t ∈ Icc (0:ℝ) 1, (⟨t,ht⟩ : unitInterval) ∈
      markedGood g n (endpointForm (Q := ↥F) h) (endpointCoupling rs) (markWeight L p.η) (b n))
    {τ : ℝ} (hτ : 0 < τ) (est : ∀ᶠ n : ℕ in atTop, ∀ j : Option ↥F,
      MarkEstimate g (endpointForm h j) (endpointCoupling rs j) n B S U J τ δ) :
    ∀ᶠ n : ℕ in atTop,
      let P := markedBlockFamily g h rs hrF L p.η n p.profile (b n) B (p.profile.outer+D)
      crossingObservation g h ρ P L H₀ cost δ → BlockObservations g h ρ P L V H₀ cost S U δ n := by
  have lower := mul_pos p.weight_pos (Real.exp_pos (-L))
  have w (t : unitInterval) := markWeight_range hL p.weight_pos.le t
  have wa (t : unitInterval) : |markWeight L p.η t| ≤ p.η :=
    (abs_of_nonneg (lower.le.trans (w t).1)).le.trans (w t).2
  filter_upwards [eventually_ge_atTop 2,vanish.eventually_lt_const hτ,
    vanish.eventually_lt_const (half_pos hδ),small,full,est] with n hn cτ cδ sm gn st
  intro P cross
  apply marked_observations g h hrF L p.η n p.profile (b n) B (p.profile.outer+D) (graphCut_nonneg B)
    hn ρ (lt_of_lt_of_le (by norm_num) p.high) p.radius
    (by linarith only [p.radius,p.profile.outer_gt,hD]) raw hV lower (fun t => (w t).1)
    p.inner_bound p.scalar_bound (fun t => (add_le_add (wa t) (le_refl (4*p.κ))).trans p.stationary_force)
    (fun t => (add_le_add (mul_le_mul_of_nonneg_left (wa t) (by norm_num : 0 ≤ (2:ℝ))) cδ.le).trans
      (by linarith only [p.hessian])) (fun t => (w t).2.trans p.reference) _ st gn cross
  intro d hd
  obtain ⟨m,grad,hess⟩ := sm d hd
  exact ⟨m.trans cτ.le,grad.trans cτ.le,hess⟩

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
