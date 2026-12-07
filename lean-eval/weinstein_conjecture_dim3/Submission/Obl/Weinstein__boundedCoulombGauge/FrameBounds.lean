import Submission.Obl.Weinstein__hessianSpectralWindows.ChartGaugeGradient
import Submission.Obl.Weinstein__hessianSpectralWindows.ChartAxes

/-! # Comparing chart bounds with bounds in the global frame -/

noncomputable section

namespace Submission.Obl.Weinstein__boundedCoulombGauge

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__smallCurvaturePrimitive
open Submission.Obl.Weinstein__hessianSpectralWindows.ChartAxes (reference reference_push reference_smoothAt)
open Submission.Obl.Weinstein__hessianSpectralWindows.ChartGaugeGradient (cover_covectors coordinate_curvature_bound)
open Set Metric MeasureTheory
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

set_option maxHeartbeats 480000 in
/-- Both the supremum and the integral of chart curvature are bounded by the
magnetic field bound and constants of the finite cover. -/
theorem chart_curvature_bounds [T2Space M] (c : BoxCover I M) (f : Frame I M) (R : ℝ) :
    ∃ B > (0:ℝ), ∃ J > (0:ℝ), ∀ (P : OneForm I (M := M)) (F : TwoForm I (M := M)),
      IsExteriorDerivative I P F → (∀ x j, |f.magnetic F x j| ≤ R) → CurvatureBounds I c F B J := by
  obtain ⟨K,hK,hcov⟩ := cover_covectors c f
  have hR : R ≤ 1 + |R| := by linarith [le_abs_self R]
  let B := 6 * K^2 * (1 + |R|)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,1 + volume.real box * B,by positivity,?_⟩
  intro P F hF hmag i
  have bound (p : BoxSpace) (hp : p ∈ box) : twoFormSize I (c.chart i) F p ≤ B := by
    have hwide : p ∈ wideBox := (ball_subset_ball (by norm_num : (1:ℝ) ≤ 2)) (box_ball ▸ hp)
    let D : BoxSpace →L[ℝ] E := mfderiv 𝓘(ℝ,BoxSpace) I (c.chart i) p
    let T : E →L[ℝ] E →L[ℝ] ℝ := F (c.chart i p)
    change ‖T.bilinearComp D D‖ ≤ B
    apply (T.bilinearComp D D).opNorm_le_bound hB.le
    intro v
    apply (T.bilinearComp D D v).opNorm_le_bound (mul_nonneg hB.le (norm_nonneg v))
    intro w
    change |F _ (mfderiv 𝓘(ℝ,BoxSpace) I (c.chart i) p v) (mfderiv 𝓘(ℝ,BoxSpace) I (c.chart i) p w)| ≤ _
    rw [← chart_curvature (c.smooth i) hF hp]
    exact coordinate_curvature_bound f hF (c.smooth i) hwide (zero_le_one.trans hK)
      (fun j => hcov i j p (box_in_double hp)) (fun j => (hmag _ j).trans hR) v w
  refine ⟨bound,?_⟩
  have fin : volume box ≠ ⊤ :=
    ((measure_mono box_in_double).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  let _ : IsFiniteMeasure (volume.restrict box) := isFiniteMeasure_restrict.mpr fin
  calc
    _ ≤ ∫ _ in box, B := integral_mono_of_nonneg (f := twoFormSize I (c.chart i) F) (.of_forall fun p => by unfold twoFormSize; positivity)
      (integrable_const _) (ae_restrict_of_forall_mem box_open.measurableSet bound)
    _ = volume.real box * B := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

omit [FiniteDimensional ℝ E] in
/-- A common chart bound on one-forms controls their three frame coefficients. -/
theorem primitive_components_bound (c : BoxCover I M) (f : Frame I M) :
    ∃ K ≥ (0:ℝ), ∀ (P : OneForm I (M := M)) L, 0 ≤ L → PrimitiveBound I c P L →
      ∀ x j, |f.components P x j| ≤ L * K := by
  let V (k : Fin c.size × Fin 3) := reference f (c.chart k.1) k.2
  have hc (k) : ContinuousOn (V k) (closedBall 0 2) := fun p hp =>
    (reference_smoothAt f (c.smooth k.1) hp k.2).continuousAt.continuousWithinAt
  choose b hb using fun k => (isCompact_closedBall _ _).exists_bound_of_continuousOn (hc k)
  obtain ⟨K,hK⟩ := Finite.bddAbove_range b
  refine ⟨max 0 K, le_max_left .., ?_⟩
  intro P L hL hP x j
  obtain ⟨i,p,hp,rfl⟩ := c.covers x
  have hvec := reference_push f (c.smooth i) (box_in_double hp) j
  calc
    _ = ‖pullOne I (c.chart i) P p (V (i,j) p)‖ := congrArg abs (congrArg (P _) hvec.symm)
    _ ≤ ‖pullOne I (c.chart i) P p‖ * ‖V (i,j) p‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ L * max 0 K := mul_le_mul (hP i p hp)
      ((hb (i,j) p (box_in_double hp)).trans ((hK (mem_range_self _)).trans (le_max_right ..)))
      (norm_nonneg _) hL

end Submission.Obl.Weinstein__boundedCoulombGauge
