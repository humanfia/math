-- Adapted from this LOT tree, o070/x0183 at fb27250, CofinalTrialErrors.lean.
-- Adapted from this LOT tree, o060/x0156 at 5d48e87, CofinalTrialErrors.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.TrialForce
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find

/-! # Simultaneous vanishing error estimates on the full cofinal family of cutoffs -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (referenceConfig reference_solves onSmooth scalarBlock)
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

/-- Choose a tolerance at each cutoff, retaining every sufficiently large cutoff. -/
theorem cofinal_tolerances (P : ℕ → ℝ → Prop)
    (good : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, P n ε) :
    ∃ α : ℕ → ℝ, (∀ n, 0 < α n) ∧ Tendsto α atTop (𝓝 0) ∧ ∀ᶠ n in atTop, P n (α n) := by
  classical
  let v (i : ℕ) : ℝ := 1/((i:ℝ)+1)
  have pos (i : ℕ) : 0 < v i := by dsimp [v]; positivity
  have cv : Tendsto v atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose N hN using fun i => eventually_atTop.mp (good (v i) (pos i))
  let p (n i : ℕ) := N i ≤ n
  let stage (n : ℕ) := Nat.findGreatest (p n) n
  have cj : Tendsto stage atTop atTop := by
    apply tendsto_atTop.mpr
    intro i
    filter_upwards [eventually_ge_atTop i,eventually_ge_atTop (N i)] with n hi hn
    exact Nat.le_findGreatest (P := p n) hi hn
  refine ⟨v ∘ stage,fun n => pos _,cv.comp cj,?_⟩
  filter_upwards [eventually_ge_atTop (N 0)] with n hn
  exact hN (stage n) n (Nat.findGreatest_spec (P := p n) (Nat.zero_le n) hn)

/-- One positive tolerance tends to zero and works at once for all states,
bounded ramp parameters, magnetic perturbations, and general Morse perturbations.
The kinetic factor applies to every trial velocity on the same graph ball. -/
theorem cofinal_trial_errors {R : ℝ} (hR : 0 ≤ R) {P : Set ℝ} (hp : IsCompact P) :
    ∃ A ≥ (0:ℝ), ∃ α : ℕ → ℝ, (∀ n, 0 < α n) ∧ Tendsto α atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ d : C n, ‖G₀ d.val‖ ≤ R →
        (∀ s ∈ P, ∀ k w : C n, (∀ x, (field g k.val x).2.1 = 0) →
          let y := monopoleResidual g h₀ 0 (G d.val,s)
          ‖y+j n k-velocity (j n) (e n) (trialPhase g n d.val) ((j n).adjoint y+k+w)‖ ≤ α n+A*‖w‖) ∧
        ∀ v : C n, let p := trialPhase g n d.val
          ‖velocity (j n) (e n) p v‖^2 ≤
            (1+(α n)^2)*(‖v‖^2+‖scalar (trialPhaseOperator g n d) v‖^2) := by
  obtain ⟨A,hA,res⟩ := compensated_perturbation g h hR hp
  refine ⟨A,hA,?_⟩
  refine cofinal_tolerances (fun n ε => ∀ d : C n, ‖G₀ d.val‖ ≤ R →
        (∀ s ∈ P, ∀ k w : C n, (∀ x, (field g k.val x).2.1 = 0) →
          let y := monopoleResidual g h₀ 0 (G d.val,s)
          ‖y+j n k-velocity (j n) (e n) (trialPhase g n d.val) ((j n).adjoint y+k+w)‖ ≤ ε+A*‖w‖) ∧
        ∀ v : C n, let p := trialPhase g n d.val
          ‖velocity (j n) (e n) p v‖^2 ≤
            (1+(ε)^2)*(‖v‖^2+‖scalar (trialPhaseOperator g n d) v‖^2)) ?_
  intro ε he
  filter_upwards [res ε he,trial_kinetic_factor g R he] with n hn hk d hd
  exact ⟨hn d hd,hk d hd⟩

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
