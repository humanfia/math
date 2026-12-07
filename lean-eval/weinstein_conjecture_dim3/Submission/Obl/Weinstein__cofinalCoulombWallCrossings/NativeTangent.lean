-- Adapted from this LOT tree, o070/x0183 at fb27250, NativeTangent.lean.
-- Adapted from this LOT tree, o060/x0157 at 8ee8e94, NativeTangent.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.PhysicalProjectionLimit
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.PhysicalTrialDynamics
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedFlowLimit

/-! # Interpreting the actual finite tangent in the ambient Coulomb equation -/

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

section Hilbert
variable {V G Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem measured_tangent (j : V →L[ℝ] Y) (e : G →L[ℝ] Y) (C σ : Y →L[ℝ] Y) (y : Y)
    (hy : C y = j (j.adjoint y)) (phase : ∀ z, C (σ (e z)) = j (j.adjoint (σ (e z)))) :
    j (tangent (j.adjoint.comp (σ.comp e)) (j.adjoint y)) =
      CorrectedFlowLimit.tangent C (e.comp e.adjoint) σ y := by
  simp only [tangent,scalar,CorrectedFlowLimit.tangent,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.comp_apply,map_sub,hy,← e.map_neg,phase]

end Hilbert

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

/-- On measured inputs with zero scalar row the auxiliary ambient projection
is the original finite spatial projection. -/
theorem projection_of_scalar_free (n : ℕ) (y : SectionL2 g)
    (hy : ∀ v, ⟪y,smoothAsLp g (S v)⟫ = 0) : P n y = j n ((j n).adjoint y) := by
  apply extended_projection_spatial D S F (CoulombAction.scalar_symm g) (CoulombAction.scalar_idem g)
    (GaugeModes.scalar_orth g (reference_solves g 0)) n (CoulombGrading.ref_invariant g n)
  intro v hv
  rw [physicalEquiv_coe,←((mem_scalarSpace D S n v).mp hv).2]
  exact hy v

theorem smooth_scalar_pair (u v : Domain g) (hu : S u = 0) :
    ⟪smoothAsLp g u,smoothAsLp g (S v)⟫ = 0 := by
  rw [←physicalEquiv_coe,←physicalEquiv_coe,(physicalEquiv g).inner_map_map,Completion.inner_coe,
    ←CoulombAction.scalar_symm g,hu,inner_zero_left]

/-- The tangent defining the native trial ODE is the tangent of the
strong-projection compactness theorem on every scalar-free raw residual. -/
theorem native_tangent (n : ℕ) (d : C n) (y : SectionL2 g) (hy : ∀ v, ⟪y,smoothAsLp g (S v)⟫ = 0) :
    j n (tangent (trialPhaseOperator g n d) ((j n).adjoint y)) =
      CorrectedFlowLimit.tangent (P n) (finiteExactProjection g n) (σ (smoothAsL4 g d.val)) y := by
  apply measured_tangent (j n) (e n) (P n) (σ (smoothAsL4 g d.val)) y (projection_of_scalar_free g n y hy)
  intro z
  obtain ⟨w,hw,_,eqn⟩ := phase_column g n d.val z
  apply projection_of_scalar_free
  intro v
  change ⟪trialPhase g n d.val z,smoothAsLp g (S v)⟫ = 0
  exact (congrArg (fun f : SectionL2 g => ⟪f,smoothAsLp g (S v)⟫) eqn).trans (smooth_scalar_pair g w v hw)

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
