-- Adapted from this LOT tree, o070/x0183 at fb27250, PerturbedGraphCrossing.lean.
-- Adapted from this LOT tree, o060/x0156 at 5d48e87, PerturbedGraphCrossing.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.GraphCrossing
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.AugmentedTrialBudget
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.TrialHarmonicObservation

/-! # Observing augmented, Morse-perturbed trial trajectories at the limiting levels -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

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
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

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
local notation "j" => spatialInclusion D S F
local notation "e" => exactInclusion D S F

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


/-- The finite action inequality and the vanishing Morse correction suffice
for an actual crossing after strong graph convergence. The auxiliary action
and its dissipation may depend on the cutoff and on time. -/
theorem forced_of_perturbed_graph {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {R : ℝ} (hR : 0 ≤ R) {P : Set ℝ} (hP : IsCompact P) (ramp : ∀ t, ρ t ∈ P)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (d v k w : ∀ n, ℝ → C (m n)) (z : ∀ n, ℝ → X (m n))
    (hd : ∀ n, ContDiff ℝ ∞ (d n)) (hz : ∀ n, ContDiff ℝ ∞ (z n))
    (bound : ∀ n t, ‖G₀ (d n t).val‖ ≤ R)
    (grad : ∀ n t, v n t = (j (m n)).adjoint (monopoleResidual g h₀ 0 (G (d n t).val,ρ t)) + k n t + w n t)
    (zv : ∀ n t, z n t = scalar (trialPhaseOperator g (m n) (d n t)) (v n t))
    (ode : ∀ n t, HasDerivAt (d n) (-tangent (trialPhaseOperator g (m n) (d n t)) (v n t)) t)
    {δ : ℝ} (mag : ∀ n t q i, |(field g (k n t).val q).1 i| ≤ δ)
    (spin : ∀ n t q, (field g (k n t).val q).2.1 = 0)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 0)) (morse : ∀ n t, ‖w n t‖ ≤ τ n)
    (x : ℕ → C(ℝ,GraphHilbert.Space A)) (y : C(ℝ,GraphHilbert.Space A))
    (core : ∀ n t, x n t = G (d n t).val) (hy : Tendsto x atTop (𝓝 y))
    (u b : ℝ → Domain g)
    (su : TimePath.Smooth I (fun p : ℝ × M => field g (u p.1) p.2))
    (sb : TimePath.Smooth I (fun p : ℝ × M => field g (b p.1) p.2))
    (limitCore : ∀ t, G (u t) = y t)
    (col : ∀ t, smoothAsLp g (A₀ (b t)) = -exactProjection g (monopoleResidual g h₀ 0 (y t,ρ t)))
    (value : ℕ → ℝ → ℝ) {l' v' : ℕ → ℝ} {l high : ℝ}
    (hl : Tendsto l' atTop (𝓝 l)) (hv : Tendsto v' atTop (𝓝 high))
    (loss : ∀ n t, ∃ a', HasDerivAt (value n) a' t ∧
      a' ≤ deriv ρ t / 2 * pairing g a (frameExterior g.frame (h+connectionForm g (d n t).val)) -
        (‖v n t‖^2+‖z n t‖^2))
    (left : ∀ n s, s ≤ 0 → value n s ≤ l' n) (right : ∀ n t, 1 ≤ t → v' n ≤ value n t) :
    ForcedCrossing g h ρ δ l high := by
  obtain ⟨B,hB,α,_,hα,control⟩ := cofinal_trial_errors g h hR hP
  have cα := hα.comp hm
  have cη : Tendsto (fun n => α (m n)+B*τ n) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,add_zero] using cα.add (tendsto_const_nhds.mul hτ)
  have cε : Tendsto (fun n => (α (m n))^2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,zero_pow (by decide : (2:ℕ) ≠ 0)] using cα.pow 2
  apply forced_of_graph_trials g h hρ m d v k z hd hz zv ode x y core hy u b su sb limitCore col
    hl hv cε cη mag spin
  · intro K _
    filter_upwards [hm.eventually control] with n hn t _
    have estimate := (hn (d n t) (bound n t)).1 (ρ t) (ramp t) (k n t) (w n t) (spin n t)
    rw [grad n t]
    exact estimate.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (morse n t) hB))
  · intro s hs t ht
    filter_upwards [hm.eventually control] with n hn
    apply augmented_trial_budget g h (m n) ρ hρ (d n) (v n) (z n) (hd n) (hz n) (zv n) (ode n)
      (value n) (α (m n)) (l' n) (v' n) _ (loss n) (left n) (right n) hs ht
    intro t
    rw [zv n t]
    exact (hn (d n t) (bound n t)).2 (v n t)

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
