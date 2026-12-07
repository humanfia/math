-- Adapted from this LOT tree, o070/x0171 at deb4397, TrialPhaseSlice.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SpatialMeasurement
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialColumns
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialSignature

/-! The physical phase slice in finite real and complex coordinates. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open Set Module MeasureTheory MorseIndex
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "X" => fun n : ℕ => State (realModes g n) (complexModes g n)

/-- The spatial representative of the tangent to the constant circle action. -/
def phaseVector (n : ℕ) (d : C n) : C n := trialRotation g n Complex.I d - trialRotation g n 0 d

theorem phase_coordinates (n : ℕ) (d : C n) :
    coordinates g n (phaseVector g n d) = phase (coordinates g n d) := by
  rw [phaseVector,map_sub,coordinates_rotate,coordinates_rotate]
  exact Prod.ext (sub_self _) (by change _ - (0:ℂ) • _ = _; rw [zero_smul,sub_zero]; rfl)

variable (h : OneForm I (M := M))

theorem phase_physical {r : ℝ} (hr : 0 < r) (n : ℕ) (d : C n) :
    (phaseVector g n d).val = Real.sqrt (2*r) • TrialColumns.rawPhase g (fieldConfig_smooth g h r d.val) := by
  apply field_injective g
  funext x
  change field g (spinRotation g Complex.I d.val - spinRotation g 0 d.val) x = _
  rw [map_sub,Pi.sub_apply,spinRotation_field,spinRotation_field,map_smul,Pi.smul_apply]
  let α := Real.sqrt (2*r)
  have pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  apply Prod.ext (by change _ - _ = α • (0 : Fin 3 → ℝ); rw [sub_self,smul_zero])
  apply Prod.ext _ (by change _ - _ = α • (0 : ℝ); rw [sub_self,smul_zero])
  change Complex.I • (field g d.val x).2.1 - (0:ℂ) • _ =
    α • (Complex.I • (α⁻¹ • (field g d.val x).2.1))
  rw [zero_smul,sub_zero,smul_comm α Complex.I,smul_smul,mul_inv_cancel₀ pos.ne',one_smul]

/-- Every vector in the finite state has a unique measured smooth representative. -/
def stateColumn (n : ℕ) : X n →ₗ[ℝ] Domain g :=
  (C n).subtype.comp (coordinates g n).symm.toLinearMap

def phaseForm (r : ℝ) (n : ℕ) (d : C n) : X n →L[ℝ] ℝ :=
  (innerSL ℝ (TrialColumns.rawPhase g (fieldConfig_smooth g h r d.val))).comp (stateColumn g n).toContinuousLinearMap

theorem phaseForm_value (r : ℝ) (n : ℕ) (d : C n) (w : X n) :
    phaseForm g h r n d w =
      ∫ x, realPair (Complex.I • (fieldConfig g h r d.val).spinor x)
        (field g (stateColumn g n w) x).2.1 ∂g.vol :=
  (real_inner_comm _ _).trans (TrialColumns.phase_pair g (fieldConfig_smooth g h r d.val) _)

set_option maxHeartbeats 1000000 in
theorem phaseForm_detects {r : ℝ} (hr : 0 < r) (n : ℕ) (d : C n) :
    phaseForm g h r n d (phase (coordinates g n d)) = 0 → phaseForm g h r n d = 0 := by
  let p := TrialColumns.rawPhase g (fieldConfig_smooth g h r d.val)
  intro hv
  rw [← phase_coordinates g n d] at hv
  change ⟪p,((coordinates g n).symm (coordinates g n (phaseVector g n d))).val⟫ = 0 at hv
  rw [ContinuousLinearEquiv.symm_apply_apply,phase_physical g h hr,real_inner_smul_right] at hv
  have hp : p = 0 := inner_self_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left
    (Real.sqrt_pos.mpr (by positivity : 0 < 2*r)).ne')
  apply ContinuousLinearMap.ext
  intro w
  change ⟪p,stateColumn g n w⟫ = 0
  rw [hp,inner_zero_left]

theorem phase_slice_image (r : ℝ) (n : ℕ) (d : C n) :
    let l := phaseForm g h r n d
    let e := ((field g).comp (stateColumn g n)).comp l.ker.subtype
    (e.range : Set (M → Variation)) =
      {v ∈ columns g r (fieldConfig g h r d.val) n |
        (∫ x, realPair (Complex.I • (fieldConfig g h r d.val).spinor x) (v x).2.1 ∂g.vol) = 0} := by
  intro l e
  rw [← TrialColumns.columns_image g (fieldConfig_smooth g h r d.val)]
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨⟨stateColumn g n w.val,((coordinates g n).symm w.val).property,rfl⟩,?_⟩
    exact (phaseForm_value g h r n d w.val).symm.trans w.property
  · rintro ⟨⟨v,hv,rfl⟩,hp⟩
    let z : C n := ⟨v,hv⟩
    let w := coordinates g n z
    have rep : stateColumn g n w = v := congrArg Subtype.val ((coordinates g n).symm_apply_apply z)
    have mem : w ∈ l.ker := by
      change phaseForm g h r n d w = 0
      rwa [phaseForm_value,rep]
    exact ⟨⟨w,mem⟩,congrArg (field g) rep⟩

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
