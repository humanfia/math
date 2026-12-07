-- Adapted from this LOT tree, o070/x0183 at fb27250, PhysicalProjectionLimit.lean.
-- Adapted from this LOT tree, o060/x0157 at 51597af, PhysicalProjectionLimit.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.TrialSpectralModes
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.PhysicalCoulombGrading
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SmoothCoulombSlab

/-! # The actual strong projection limits for the physical ordinary trial family -/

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
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open CorrectedInterior Filter UniformSpace HessianGradient MorseIndex
open scoped Manifold ContDiff Topology GraphHilbert VariationHilbert RealInnerProductSpace
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "F" => physicalEquiv g
local notation "C" => spatialSpace D S
local notation "j₀" => spatialInclusion D S F
local notation "e₀" => exactInclusion D S F
local notation "g₀" => And.left (reference_solves g (0 : OneForm I (M := M)))

local instance : (exactConnections g).HasOrthogonalProjection := by
  let : CompleteSpace (exactConnections g) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

/-- The closed range used in spectral exhaustion is exactly the continuum
exact-gradient space entering the scalar equation. -/
theorem closed_reference_exact : closedExact D S F = exactConnections g := by
  apply congrArg Submodule.topologicalClosure
  apply congrArg LinearMap.range
  apply LinearMap.ext
  intro v
  change F (((D).op (S v) : Domain g) : L2 g) = smoothAsLp g (referenceHessian g (S v))
  rw [physicalEquiv_coe]
  exact congrArg (smoothAsLp g) (reference_scalar_column g 0 v)

def finiteExactProjection (n : ℕ) : SectionL2 g →L[ℝ] SectionL2 g := (e₀ n).comp (e₀ n).adjoint

theorem finite_exact_norm (n : ℕ) : ‖finiteExactProjection g n‖ ≤ 1 := by
  have eq : finiteExactProjection g n = (windowRange F (exactSpace D S n)).starProjection :=
    ContinuousLinearMap.ext (fun y => (projection_window F (exactSpace D S n) y).symm)
  rw [eq]
  exact Submodule.starProjection_norm_le _

theorem finite_exact_self (n : ℕ) : (finiteExactProjection g n).adjoint = finiteExactProjection g n := by
  rw [finiteExactProjection,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]

theorem native_projection_limits (y : SectionL2 g) :
    Tendsto (fun n => finiteExactProjection g n y) atTop (𝓝 (exactProjection g y)) ∧
    Tendsto (fun n => extendedSpatialProjection D S F n y) atTop (𝓝 ((exactConnections g)ᗮ.starProjection y)) := by
  let : (closedExact D S F).HasOrthogonalProjection := (closed_reference_exact g).symm ▸ inferInstance
  have ex := exact_projection_limit D S F (CoulombAction.scalar_symm g) (CoulombAction.scalar_idem g)
    (CoulombGrading.ref_invariant g) y
  have co := extended_projection_limit D S F (CoulombAction.scalar_symm g) (CoulombAction.scalar_idem g)
    (CoulombGrading.ref_invariant g) y
  have proj (U V : Submodule ℝ (SectionL2 g)) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
      (eq : U = V) : U.starProjection = V.starProjection := by subst V; rfl
  rw [proj _ _ (closed_reference_exact g)] at ex
  rw [proj _ _ (congrArg (fun Z : Submodule ℝ (SectionL2 g) => Zᗮ) (closed_reference_exact g))] at co
  exact ⟨ex,co⟩

theorem reference_spatial_preserved (n : ℕ) (v : C n) : (D).op v.val ∈ C n := by
  obtain ⟨hw,hs,hd⟩ := (mem_spatialSpace D S n _).mp v.property
  have sq := GaugeModes.square_commutes (CoulombAction.scalar_symm g) (D).symmetric
    (GaugeModes.scalar_square g (reference_solves g 0))
  exact (mem_spatialSpace D S n _).mpr ⟨preserves_band _ _ hw,hd,by rw [←sq,hs,map_zero,map_zero]⟩

/-- Both projector identities for the linear Hessian hold identically at
every cutoff, before passage to a limit. -/
theorem native_spatial_projection (n : ℕ) (v : C n) :
    extendedSpatialProjection D S F n (j₀ n v) = j₀ n v ∧ finiteExactProjection g n (j₀ n v) = 0 := by
  have ez : (e₀ n).adjoint (j₀ n v) = 0 := by
    apply ext_inner_right ℝ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_left,inner_zero_left]
    exact reference_perp D S F (CoulombAction.scalar_symm g) n v z
  have vw : j₀ n v ∈ windowRange F (space D n) := ⟨⟨v.val,v.property.1⟩,rfl⟩
  constructor
  · rw [extended_projection_value,Submodule.starProjection_eq_self_iff.mpr vw,ez,map_zero,sub_zero]
  · change e₀ n ((e₀ n).adjoint (j₀ n v)) = 0
    rw [ez,map_zero]

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
