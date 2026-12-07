-- Adapted from this LOT tree, o070/x0183 at fb27250, GraphCrossing.lean.
-- Adapted from this LOT tree, o060/a4dfda0 at a4dfda0, GraphCrossing.lean.
-- Adapted from this LOT tree, o060/x0156 at 0a17c84, GraphCrossing.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.GraphCylinderLimit
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SmoothBasedCore
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.MeasuredCrossingLimit

/-! # A genuine forced crossing from a convergent sequence of finite Coulomb trajectories -/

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
open ReferenceFlow
open CorrectedInterior ReferenceFlow.Picard
open Submission.Obl.Weinstein__expandingSlabGainApproximation

open Submission.Lib.CoulombTrialData
open scoped Interval
local notation "A" => operator g h₀ 0 1
local notation "A₀" => operator g g₀ 0 1

/-- A locally converging sequence of ordinary Coulomb graph trajectories gives
the required temporal crossing. The signed exact-column identity identifies
the scalar supplied by the smooth spatial compactness theorem. -/
theorem forced_of_graph_trials {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (m : ℕ → ℕ)
    (d v k : ∀ n, ℝ → C (m n)) (z : ∀ n, ℝ → X (m n))
    (hd : ∀ n, ContDiff ℝ ∞ (d n)) (hz : ∀ n, ContDiff ℝ ∞ (z n))
    (zv : ∀ n t, z n t = scalar (trialPhaseOperator g (m n) (d n t)) (v n t))
    (ode : ∀ n t, HasDerivAt (d n) (-tangent (trialPhaseOperator g (m n) (d n t)) (v n t)) t)
    (x : ℕ → C(ℝ,GraphHilbert.Space A)) (w : C(ℝ,GraphHilbert.Space A))
    (core : ∀ n t, x n t = G (d n t).val) (hw : Tendsto x atTop (𝓝 w))
    (u b : ℝ → Domain g)
    (su : TimePath.Smooth I (fun p : ℝ × M => field g (u p.1) p.2))
    (sb : TimePath.Smooth I (fun p : ℝ × M => field g (b p.1) p.2))
    (limitCore : ∀ t, G (u t) = w t)
    (col : ∀ t, smoothAsLp g (A₀ (b t)) = -exactProjection g (monopoleResidual g h₀ 0 (w t,ρ t)))
    {l' v' ε η : ℕ → ℝ} {l high δ : ℝ}
    (hl : Tendsto l' atTop (𝓝 l)) (hv : Tendsto v' atTop (𝓝 high))
    (he : Tendsto ε atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 0))
    (mag : ∀ n t q i, |(field g (k n t).val q).1 i| ≤ δ)
    (spin : ∀ n t q, (field g (k n t).val q).2.1 = 0)
    (small : ∀ K : Set ℝ, IsCompact K → ∀ᶠ n in atTop, ∀ t ∈ K,
      ‖monopoleResidual g h₀ 0 (G (d n t).val,ρ t)+j (m n) (k n t)-
        velocity (j (m n)) (e (m n)) (trialPhase g (m n) (d n t).val) (v n t)‖ ≤ η n)
    (budget : ∀ s ≤ 0, ∀ t ≥ 1, ∀ᶠ n in atTop,
      (∫ τ in s..t, ‖KineticTests.path g (KineticTests.smooth_velocity g
        (smooth_trajectoryField g h (m n) (hd n) (hz n))) τ‖^2) ≤ (1+ε n) *
        ((∫ τ in s..t, contactPower g ρ (fun p => (trajectoryField g h (m n) (d n) (z n) p).1) τ) -
          (v' n-l' n))) :
    ForcedCrossing g h ρ δ l high := by
  let familyField (n : ℕ) := trajectoryField g h (m n) (d n) (z n)
  let W := basedField g h u b
  have hF (n : ℕ) : TimePath.Smooth I (familyField n) := smooth_trajectoryField g h (m n) (hd n) (hz n)
  have hW : TimePath.Smooth I W := smooth_basedField g h u b su sb
  have hc := physical_limit_of_graph g h ⟨ρ,hρ.continuous⟩ m d v k z (fun n => (hz n).continuous) zv
    x w core hw hF hW (fun t => by
      change KineticTests.path g hW t = reconstructed g h (graphValue g h₀ 0 1 (w t))
        (-exactProjection g (monopoleResidual g h₀ 0 (w t,ρ t)))
      rw [← col t,← limitCore t,graphValue_test,physicalEquiv_coe]
      exact limit_reconstructed g h u b hW (fun _ _ => rfl) t) hη small
  apply forced_of_measured_limit g h hρ hF hW hc hl hv he hη _ budget
  intro s t _
  filter_upwards [small (Icc s t) isCompact_Icc] with n hn
  intro τ hτ
  exact trajectory_force g h (m n) ρ (d n) (z n) (v n τ) (k n τ) τ (zv n τ) (ode n τ)
    (mag n τ) (spin n τ) (hn τ hτ)

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
