-- Adapted from this LOT tree, o070/x0171 at deb4397, MeasuredAction.lean.
-- Adapted from this LOT tree, o060/795133c at 795133c, MeasuredAction.lean.
-- Adapted from this LOT tree, o060/x0156 at 97ddc20, MeasuredAction.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.ActionDensity
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.PenalizedAction
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SampleDrivers

/-! # Calibration of the Coulomb action against physical endpoint measurements -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (referenceConfig reference_solves onSmooth scalarBlock formTest connectionForm connection_components
   contactLinear translated_value)
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard (referenceHessian referenceHessian_blocks)
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity (couplingTest)
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleCurve Submission.Lib.MonopoleActionArcs
open Set MeasureTheory MorseIndex CappedProfile ActionConfinement HessianGradient SpectralBands
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "h₀" => And.left (reference_solves g h)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)

/-- The reference contribution to the charge minus the coupling times energy. -/
def referenceOffset (s : ℝ) : ℝ :=
  (-pairing g h (frameExterior g.frame h) + s * pairing g a (frameExterior g.frame h))/2

omit [T2Space M] [I.Boundaryless] in
private theorem test_contact (v : Domain g) :
    ⟪couplingTest g,formTest g v⟫ = contactLinear g (connectionForm g v) := by
  rw [inner_eq]
  unfold contactLinear
  rw [connection_components]
  apply integral_congr_ae (.of_forall fun x => ?_)
  change variationPair (g.frame.components a x,0,0) ((field g v x).1,0,0) = _
  simp [variationPair,realPair]

private theorem test_helicity (v : Domain g) :
    ⟪referenceHessian g (formTest g v),formTest g v⟫ =
      pairing g (connectionForm g v) (frameExterior g.frame (connectionForm g v)) := by
  rw [inner_eq]
  unfold pairing
  simp_rw [frame_magnetic_curl g.frame (frameExterior_derivative g.frame (connectionForm g v)),connection_components]
  apply integral_congr_ae (.of_forall fun x => ?_)
  rw [referenceHessian_blocks]
  have form (y : M) : field g (formTest g v) y = ((field g v y).1,0,0) := rfl
  simp_rw [form]
  have dz (j : Fin 3) : g.frame.deriv j (fun _ : M => (0:ℝ)) x = 0 := by
    rw [Frame.deriv,mfderiv_const]
    rfl
  simp [fiberPair_apply,variationPair,realPair,dz,mul_comm]

theorem physical_action_integrals (n : ℕ) (s : ℝ) (d : C n) :
    physicalAction g h n (s,d) =
      pairing g (connectionForm g d.val) (frameExterior g.frame (connectionForm g d.val))/2 +
        s * contactLinear g (connectionForm g d.val) + diracTerm g h d.val/2 := by
  change CoulombAction.action g h₀ 0 s (G d.val) = _
  rw [smooth_action g h s d.val (no_scalar g ((mem_spatialSpace (D) (S) n d.val).mp d.property).2.1),
    test_contact,test_helicity]
  ring

/-- On every smooth spatial field the calibrated action differs from the
measured value by exactly half the spinor Dirac pairing. -/
theorem calibrated_action (s : ℝ) (v : Domain g) (sp : ∀ x, (field g v x).2.2 = 0)
    (w : Configuration I M) (pot : w.potential = h+connectionForm g v)
    (curv : IsExteriorDerivative I w.potential w.curvature) :
    CoulombAction.action g h₀ 0 s (G v) + referenceOffset g h s =
      criticalValue g h s w + diracTerm g h v / 2 := by
  rw [smooth_action g h s v sp,test_contact,test_helicity,criticalValue,translated_value g h _ s w pot curv]
  unfold referenceOffset
  ring

/-- The Dirac pairing is controlled by the measured residual even away from a critical point. -/
theorem dirac_error (s : ℝ) (v : Domain g) (sp : ∀ x, (field g v x).2.2 = 0) :
    |diracTerm g h v| ≤ ‖monopoleResidual g h₀ 0 (G v,s)‖ * ‖v-formTest g v‖ := by
  have eqn : ⟪monopoleResidual g h₀ 0 (G v,s),smoothAsLp g (v-formTest g v)⟫ = diracTerm g h v := by
    rw [CoulombAction.residual_test_pair]
    apply integral_congr_ae (.of_forall fun x => ?_)
    rw [CoulombAction.spatial_residual_rows g h v sp s x]
    have spin : field g (v-formTest g v) x = (0,(field g v x).2.1,0) := by
      change ((field g v x).1-(field g v x).1,(field g v x).2.1-0,(field g v x).2.2-0) = _
      simp [sp]
    rw [spin]
    simp [variationPair]
  rw [← eqn,← norm_smoothAsLp g (v-formTest g v)]
  exact abs_real_inner_le_norm _ _

variable {Q : Type*} [Fintype Q] (r : Q → ℝ)

/-- A single continuous choice of offset, exact on the reference and every sampled fiber. -/
def sampleOffset (p : unitInterval) : ℝ := interpolation p * referenceOffset g h (coupling r p)

omit [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
theorem continuous_sampleOffset : Continuous (sampleOffset g h r) := by
  unfold sampleOffset interpolation coupling referenceOffset
  fun_prop

omit [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
theorem sampleOffset_value (hr : ∀ q, 1 ≤ r q) (q : Q) :
    sampleOffset g h r (sampleTime r hr q) = referenceOffset g h (r q) := by
  have hc := sample_coefficients r hr 0 0 0 q
  have θ := congrArg Prod.fst hc
  have s := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hc
  unfold sampleOffset
  rw [show interpolation (sampleTime r hr q) = 1 from θ,
    show coupling r (sampleTime r hr q) = r q from s,one_mul]

omit [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
theorem sampleOffset_zero : sampleOffset g h r 0 = 0 := by simp [sampleOffset,interpolation]

theorem sample_calibrated (n : ℕ) (s : ℝ) (x : C n) (w : Configuration I M)
    (pot : w.potential = h+connectionForm g x.val) (curv : IsExteriorDerivative I w.potential w.curvature) :
    |physicalAction g h n (s,x) + referenceOffset g h s - criticalValue g h s w| ≤
      ‖monopoleResidual g h₀ 0 (G x.val,s)‖ * ‖x.val-formTest g x.val‖/2 := by
  have sp := no_scalar g ((mem_spatialSpace D S n x.val).mp x.property).2.1
  change |CoulombAction.action g h₀ 0 s (G x.val)+_ - _| ≤ _
  rw [calibrated_action g h s x.val sp w pot curv,add_sub_cancel_left,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (dirac_error g h s x.val sp) (by norm_num)

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
