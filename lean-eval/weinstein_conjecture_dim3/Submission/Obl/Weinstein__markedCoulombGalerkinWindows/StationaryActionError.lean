-- Adapted from this LOT tree, o070/x0171 at deb4397, StationaryActionError.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SpatialMeasurement
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.PenalizedAction

/-! At a stationary field the calibration error uses only the spinor component
of the added finite perturbation. The harmonic penalty can vary independently. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (onSmooth scalarBlock referenceConfig reference_solves)
open Set MeasureTheory SpectralBands HessianGradient MorseIndex ActionConfinement
open Submission.Lib
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "j" => spatialInclusion D S (physicalEquiv g)
local notation "h₀" => And.left (reference_solves g h)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)

def spinorColumn (n : ℕ) (d : C n) : C n := d - trialRotation g n 0 d

theorem spinorColumn_field (n : ℕ) (d : C n) (x : M) :
    field g (spinorColumn g n d).val x = (0,(field g d.val x).2.1,0) := by
  change field g (d.val - spinRotation g 0 d.val) x = _
  rw [map_sub,Pi.sub_apply,spinRotation_field]
  exact Prod.ext (sub_self _) (Prod.ext (by change _ - (0:ℂ) • _ = _; rw [zero_smul,sub_zero]) (sub_self _))

theorem spinorColumn_orthogonal (n : ℕ) (d k : C n) (hk : ∀ x, (field g k.val x).2.1 = 0) :
    ⟪k,spinorColumn g n d⟫ = 0 := by
  change ⟪k.val,(spinorColumn g n d).val⟫ = 0
  rw [inner_eq]
  apply integral_eq_zero_of_ae (.of_forall fun x => ?_)
  rw [spinorColumn_field,fiberPair_apply]
  simp [variationPair,hk,realPair]

theorem spinorColumn_gradient (n : ℕ) (r : ℝ) (d : C n) :
    ⟪physicalGradient g h n (r,d),spinorColumn g n d⟫ = diracTerm g h d.val := by
  let v := spinorColumn g n d
  let y := monopoleResidual g h₀ 0 (G d.val,r)
  change ⟪(j n).adjoint y,v⟫ = _
  rw [(j n).adjoint_inner_left v y,show j n v = smoothAsLp g v.val from physicalEquiv_coe g v.val]
  rw [CoulombAction.residual_test_pair]
  apply integral_congr_ae (.of_forall fun x => ?_)
  have sp := no_scalar g ((mem_spatialSpace ..).mp d.property).2.1
  rw [CoulombAction.spatial_residual_rows g h d.val sp r x,show field g v.val x = _ from spinorColumn_field g n d x]
  simp [variationPair]

/-- The effects of the small invariant Morse perturbation on its value and
first derivative suffice for the sampled action observation. -/
theorem stationary_action_error (n : ℕ) (r : ℝ) (d k w : C n) (m : ℝ)
    (hk : ∀ x, (field g k.val x).2.1 = 0) (crit : physicalGradient g h n (r,d) + k + w = 0) :
    |physicalAction g h n (r,d) + referenceOffset g h r + m -
      MonopoleCurve.criticalValue g h r (fieldConfig g h r d.val)| ≤
      |m| + ‖w‖ * ‖spinorColumn g n d‖/2 := by
  let v := spinorColumn g n d
  have row := congrArg (fun z : C n => ⟪z,v⟫) crit
  change ⟪physicalGradient g h n (r,d) + k + w,v⟫ = ⟪(0:C n),v⟫ at row
  rw [inner_add_left,inner_add_left,spinorColumn_gradient,spinorColumn_orthogonal g n d k hk,
    add_zero,inner_zero_left] at row
  have diff := calibrated_action g h r d.val (no_scalar g ((mem_spatialSpace ..).mp d.property).2.1)
    (fieldConfig g h r d.val) rfl (fieldConfig_curvature g h r d.val)
  change physicalAction g h n (r,d) + referenceOffset g h r = _ at diff
  rw [diff,show MonopoleCurve.criticalValue g h r (fieldConfig g h r d.val) +
      diracTerm g h d.val / 2 + m - MonopoleCurve.criticalValue g h r (fieldConfig g h r d.val) =
      m + diracTerm g h d.val / 2 by ring]
  apply (abs_add_le ..).trans
  apply add_le_add le_rfl
  rw [abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ)),show diracTerm g h d.val = -⟪w,v⟫ from eq_neg_of_add_eq_zero_left row,
    abs_neg]
  exact div_le_div_of_nonneg_right (abs_real_inner_le_norm w v) (by norm_num)

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
