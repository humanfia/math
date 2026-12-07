-- Adapted from this LOT tree, o070/x0183 at fb27250, NativeResidualTests.lean.
-- Adapted from this LOT tree, o060/x0157 at 72e9ad7, NativeResidualTests.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.NativeTangent
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.PenalizedAction
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.ReferenceConnectionTwist

/-! # The scalar and horizontal tests of the native penalized gradient -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (reference_solves onSmooth scalarBlock)
open Filter UniformSpace MorseIndex
open scoped Manifold ContDiff Topology GraphHilbert VariationHilbert RealInnerProductSpace
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open CorrectedInterior

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "F" => physicalEquiv g
local notation "C" => spatialSpace D S
local notation "j" => spatialInclusion D S F
local notation "e" => exactInclusion D S F
local notation "g₀" => And.left (reference_solves g (0 : OneForm I (M := M)))
local notation "σ" => GaugePrimitive.phaseMap g g₀ 0 1
local notation "P" => extendedSpatialProjection D S F

local notation "K₀" => GraphHilbert.testGraph (operator g g₀ 0 1)
variable (h : OneForm I (M := M))
local notation "h₀" => And.left (reference_solves g h)
local notation "Kₕ" => GraphHilbert.testGraph (operator g h₀ 0 1)

/-- The ambient residual for a finite interpolation with an additional
physical spatial trial force. -/
def interpolatedTrialResidual (n : ℕ) (θ r : ℝ) (d k : C n) : SectionL2 g :=
  (1-θ) • monopoleResidual g g₀ 0 (K₀ d.val,r)+θ • monopoleResidual g h₀ 0 (Kₕ d.val,r)+j n k

theorem interpolated_trial_tests (n : ℕ) (θ r : ℝ) (d k : C n)
    (hk : ∀ x, (field g k.val x).2.1 = 0) :
    let y := interpolatedTrialResidual g h n θ r d k
    (∀ v, ⟪y,smoothAsLp g (S v)⟫ = 0) ∧
    (∀ z, ⟪y,e n z+trialPhase g n d.val z⟫ = 0) ∧
    (j n).adjoint y = (1-θ) • physicalGradient g 0 n (r,d)+θ • physicalGradient g h n (r,d)+k := by
  dsimp only
  have core : j n k = smoothAsLp g k.val := physicalEquiv_coe g _
  have right : (j n).adjoint (j n k) = k := by
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact window_inner F (C n) k w
  constructor
  · intro v
    simp only [interpolatedTrialResidual,inner_add_left,real_inner_smul_left,
      residual_no_scalar g 0 n d r v,residual_no_scalar g h n d r v,core,
      smooth_scalar_pair g k.val v ((mem_spatialSpace ..).mp k.property).2.1,mul_zero,add_zero]
  constructor
  · intro z
    have pure : ⟪j n k,e n z+trialPhase g n d.val z⟫ = 0 :=
      (inner_add_right ..).trans (by rw [reference_perp D S F (CoulombAction.scalar_symm g) n k z,
        connection_phase g n d.val k hk z,zero_add])
    simp only [interpolatedTrialResidual,inner_add_left,real_inner_smul_left,
      trial_horizontal g 0 n d r z,trial_horizontal g h n d r z,pure,mul_zero,add_zero]
  · simp only [interpolatedTrialResidual,map_add,map_smul,right]
    rfl

/-- The actual familyGradient, plus a spin-free wall force, satisfies both
tests of native_graph_compact at every cutoff and every parameter value. -/
theorem penalized_trial_tests (n : ℕ) (q : Driver) (d k : C n)
    (hk : ∀ x, (field g k.val x).2.1 = 0) :
    let total := q.2.2 • harmonicGradient g n d+k
    let y := interpolatedTrialResidual g h n q.1 q.2.1 d total
    (∀ v, ⟪y,smoothAsLp g (S v)⟫ = 0) ∧
    (∀ z, ⟪y,e n z+trialPhase g n d.val z⟫ = 0) ∧
    (j n).adjoint y = familyGradient g h n (q,d)+k := by
  let total := q.2.2 • harmonicGradient g n d+k
  have pure (x : M) : (field g total.val x).2.1 = 0 := by
    change q.2.2 • (field g (harmonicGradient g n d).val x).2.1+(field g k.val x).2.1 = 0
    rw [harmonic_spinor,hk,smul_zero,zero_add]
  obtain ⟨row,hz,grad⟩ := interpolated_trial_tests g h n q.1 q.2.1 d total pure
  exact ⟨row,hz,grad.trans (add_assoc _ _ _).symm⟩

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
