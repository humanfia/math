-- Adapted from this LOT tree, o070/x0171 at deb4397, GalerkinSpatialCoordinates.lean.
import Submission.Lib.CoulombGalerkin
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MarkedBlockSequence
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialGaugeLift

/-! Orthonormal physical coordinates on the spatial Coulomb spectral window. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation Submission.Lib.CoulombTrialData
open Submission.Lib.CoulombGalerkin (Modes)
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open MorseIndex InvariantMorse MeasureTheory Module Set
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

set_option maxHeartbeats 1500000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (n : ℕ)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "X" => exactSpace D S
local notation "origin" => Submission.Lib.CoulombGalerkin.origin I M

def spatialOrtho : C n ≃ₗᵢ[ℝ] Modes (finrank ℝ (C n)) := (stdOrthonormalBasis ℝ (C n)).repr

def exactOrtho : X n ≃ₗᵢ[ℝ] Modes (finrank ℝ (X n)) := (stdOrthonormalBasis ℝ (X n)).repr

local notation "j" => spatialOrtho g n
local notation "e" => exactOrtho g n

def spatialField : Modes (finrank ℝ (C n)) →ₗ[ℝ] (M → Variation) :=
  (field g).comp ((C n).subtype.comp (j).symm.toLinearEquiv.toLinearMap)

theorem origin_smooth : ContMDiff I 𝓘(ℝ,Spinor) ∞ (origin).spinor := contMDiff_const

theorem spatialField_range : range (spatialField g n) = columns g 0 origin n := by
  rw [← TrialColumns.columns_image g (origin_smooth (I := I) (M := M))]
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨((j).symm x).val,((j).symm x).property,rfl⟩
  · rintro ⟨d,hd,rfl⟩
    exact ⟨j ⟨d,hd⟩,by simp [spatialField]⟩

theorem spatialField_metric (x y : Modes (finrank ℝ (C n))) :
    ⟪x,y⟫ = ∫ q, ⟪fiberEquiv (spatialField g n x q),fiberEquiv (spatialField g n y q)⟫ ∂g.vol := by
  rw [← (j).symm.inner_map_map x y]
  change ⟪((j).symm x).val,((j).symm y).val⟫ = _
  change (∫ p, SpectralBands.fiberPair (field g ((j).symm x).val p) (field g ((j).symm y).val p) ∂g.vol) = _
  apply integral_congr_ae (.of_forall fun q => ?_)
  rw [Submission.Obl.Weinstein__irreducibleActionHalfArcs.physical_inner_pair,SpectralBands.fiberPair_apply]
  rfl

theorem native_reference_index :
    referenceIndex g n = negativeDimension (columns g 0 origin n) (shiftedForm g 0 origin 0 0) := by
  exact_mod_cast (reference_dimension g (origin_smooth (I := I) (M := M)) 0 n).symm

theorem spatialHessian_field (d : C n) :
    field g ((D).op d.val) = hessian g 0 origin 0 (field g d.val) := by
  rw [← TrialColumns.reference_eq g (origin_smooth (I := I) (M := M)) 0]
  exact operator_field g _ _ _ _

def coordinateHarmonic : Submodule ℝ (Modes (finrank ℝ (C n))) :=
  (trialHarmonic g n).map (j).toLinearEquiv.toLinearMap

theorem coordinateHarmonic_spec (v : Modes (finrank ℝ (C n))) :
    v ∈ coordinateHarmonic g n ↔ hessian g 0 origin 0 (spatialField g n v) = 0 ∧
      ∀ x, (spatialField g n v x).2.1 = 0 := by
  let d := (j).symm v
  have src : v ∈ coordinateHarmonic g n ↔ d ∈ trialHarmonic g n := by
    constructor
    · rintro ⟨w,hw,eqn⟩
      exact (show w = d from (j).injective (eqn.trans ((j).apply_symm_apply v).symm)) ▸ hw
    · exact fun hd => ⟨d,hd,(j).apply_symm_apply v⟩
  rw [src]
  change (D).op d.val = 0 ∧ _ ↔ hessian g 0 origin 0 (field g d.val) = 0 ∧ _
  rw [← spatialHessian_field g n d,← (field g).map_zero, (field_injective g).eq_iff]
  rfl

theorem physical_graphNorm (d : C n) :
    Real.sqrt (‖j d‖^2 + ∫ x, ‖fiberEquiv (hessian g 0 origin 0 (field g d.val) x)‖^2 ∂g.vol) =
      ‖windowGraph g n d‖ := by
  rw [(j).norm_map,← spatialHessian_field,← Real.sqrt_sq (norm_nonneg (windowGraph g n d)),windowGraph_norm,
    norm_sq_eq]
  congr 2
  apply integral_congr_ae (.of_forall fun q => ?_)
  rw [← real_inner_self_eq_norm_sq,Submission.Obl.Weinstein__irreducibleActionHalfArcs.physical_inner_pair,
    SpectralBands.fiberPair_apply]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
