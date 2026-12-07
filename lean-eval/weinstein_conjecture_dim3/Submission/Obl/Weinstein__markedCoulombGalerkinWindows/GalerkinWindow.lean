-- Adapted from this LOT tree, o070/x0171 at deb4397, GalerkinWindow.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GalerkinScalarModes

/-! The shared physical window, including its signed phase and harmonic projection. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.CoulombGalerkin (Modes)
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open MorseIndex MeasureTheory Module Set UniformSpace SpectralBands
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
local notation "j" => spatialOrtho g n
local notation "e" => exactOrtho g n
local notation "inc" => spatialInclusion D S (physicalEquiv g)

def coordinatePhase : Modes (finrank ℝ (C n)) →L[ℝ]
    Modes (finrank ℝ (X n)) →L[ℝ] Modes (finrank ℝ (C n)) := LinearMap.toContinuousLinearMap {
  toFun := fun d => (j).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((trialPhaseOperator g n ((j).symm d)).comp (e).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  map_add' d f := by ext1 z; simp
  map_smul' c d := by ext1 z; simp }

theorem coordinatePhase_pair (d : Modes (finrank ℝ (C n))) (u : Modes (finrank ℝ (X n)))
    (v : Modes (finrank ℝ (C n))) :
    ⟪coordinatePhase g n d u,v⟫ = ∫ x, realPair
      ((scalarCoordinate g n u x) • (Complex.I • (spatialField g n d x).2.1)) (spatialField g n v x).2.1 ∂g.vol := by
  let b := (j).symm d
  let w := (j).symm v
  let z := (e).symm u
  change ⟪j (trialPhaseOperator g n b z),v⟫ = _
  have eqn := (j).inner_map_map (trialPhaseOperator g n b z) w
  rw [show j w = v from (j).apply_symm_apply v] at eqn
  rw [eqn]
  change ⟪(inc n).adjoint (trialPhase g n b.val z),w⟫ = _
  rw [ContinuousLinearMap.adjoint_inner_left,potentialLift_phase]
  change ⟪smoothAsLp g (CoulombAction.phaseTest g (potentialLift g n z) b.val),physicalEquiv g (w.val : L2 g)⟫ = _
  rw [← physicalEquiv_coe,(physicalEquiv g).inner_map_map,Completion.inner_coe,inner_eq]
  apply integral_congr_ae (.of_forall fun x => ?_)
  rw [CoulombAction.phaseTest_field,fiberPair_apply]
  simp [variationPair]
  rfl

variable [ConnectedSpace M]

def presentedWindow : Submission.Lib.CoulombGalerkin.Window g n where
  spatialRank := finrank ℝ (C n)
  exactRank := finrank ℝ (X n)
  field := spatialField g n
  field_range := spatialField_range g n
  field_metric := spatialField_metric g n
  primitive := scalarCoordinate g n
  primitive_range := scalarCoordinate_range g n
  exact_metric := scalarCoordinate_metric g n
  harmonic := coordinateHarmonic g n
  harmonic_spec := coordinateHarmonic_spec g n
  phaseMap := coordinatePhase g n
  phase_pair := coordinatePhase_pair g n

theorem presented_graph (d : C n) :
    (presentedWindow g n).graphNorm (j d) = ‖windowGraph g n d‖ := by
  change Real.sqrt (‖j d‖^2 + ∫ x, ‖fiberEquiv (hessian g 0 _ 0 (field g ((j).symm (j d)).val) x)‖^2 ∂g.vol) = _
  rw [(j).symm_apply_apply]
  exact physical_graphNorm g n d

theorem presented_height (d : C n) :
    (presentedWindow g n).height (j d) = trialHeight g n d := by
  have proj := Submodule.starProjection_map_apply (j) (trialHarmonic g n) (j d)
  rw [(j).symm_apply_apply] at proj
  change Real.sqrt (1+‖(coordinateHarmonic g n).starProjection (j d)‖^2) =
    Real.sqrt (1+‖(trialHarmonic g n).starProjection d‖^2)
  rw [show (coordinateHarmonic g n).starProjection (j d) = _ from proj,(j).norm_map]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
