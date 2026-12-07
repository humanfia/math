-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Trace/NormalVolume.lean.
-- Adapted from this LOT tree, o022/x0046 at b2372b6, Submission/Obl/Weinstein__abelianDiracGradingAsymptotic/NormalVolume.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Trace.NormalCharts
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedVolume

/-! # The frame volume in centered orthonormal coordinates -/

noncomputable section

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Trace

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__smallCurvaturePrimitive Submission.Obl.Weinstein__framedPrimitivePairing
open MeasureTheory Set Metric
open scoped Manifold ContDiff ENNReal

private def boxFromPi (v : Fin 3 → ℝ) : BoxSpace := (v 0, ⟨v 1, v 2⟩)

private theorem boxFromPi_preserves : MeasurePreserving boxFromPi :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod
    ((Complex.volume_preserving_equiv_real_prod.symm _).comp (volume_preserving_finTwoArrow ℝ))).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

private theorem boxFromPi_axes (v : Fin 3 → ℝ) : boxFromPi v = ∑ k, v k • Frame.boxAxis k := by
  apply Prod.ext
  · simp [boxFromPi, Fin.sum_univ_three, Frame.boxAxis]
  · apply Complex.ext <;> simp [boxFromPi, Fin.sum_univ_three, Frame.boxAxis]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

private def coframeMatrix (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) (p : BoxSpace) :
    Matrix (Fin 3) (Fin 3) ℝ := fun j k => chartCovector c f i j p (Frame.boxAxis k)

omit [FiniteDimensional ℝ E] in
private theorem fromBox_component (c : BoxCover I M) (f : Frame I M) (i : Fin c.size)
    (p v : BoxSpace) (j : Fin 3) : fromBox c f i p v j = chartCovector c f i j p v := by
  change EuclideanSpace.proj j (fromBox c f i p v) = _
  simp [fromBox, map_sum, EuclideanSpace.basisFun_apply, PiLp.single_apply]

omit [FiniteDimensional ℝ E] in
private theorem fromBox_matrix (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) (p : BoxSpace) :
    fromBox c f i p ∘ boxFromPi = (WithLp.toLp 2) ∘ (coframeMatrix c f i p).toLin' := by
  funext v
  ext j
  change fromBox c f i p (boxFromPi v) j = (coframeMatrix c f i p).mulVec v j
  rw [fromBox_component, boxFromPi_axes, map_sum]
  simp [coframeMatrix, Matrix.mulVec, dotProduct, mul_comm]

omit [FiniteDimensional ℝ E] in
private theorem fromBox_measure (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) {p : BoxSpace}
    (hp : p ∈ box) : MeasurePreserving (fromBox c f i p) volume
      (ENNReal.ofReal (f.boxDensity (c.chart i) p)⁻¹ • volume) := by
  let A := coframeMatrix c f i p
  have hd : 0 < |A.det| := frame_boxDensity_pos f (c.smooth i) (box_in_double hp)
  have hA : MeasurePreserving A.toLin' volume (ENNReal.ofReal |A.det|⁻¹ • volume) := by
    refine ⟨A.toLin'.continuous_of_finiteDimensional.measurable, ?_⟩
    simpa only [abs_inv] using Real.map_matrix_volume_pi_eq_smul_volume_pi (abs_pos.mp hd)
  have h := ((PiLp.volume_preserving_toLp (Fin 3)).smul_measure (ENNReal.ofReal |A.det|⁻¹)).comp hA
  refine ⟨(fromBox c f i p).continuous.measurable, ?_⟩
  rw [← boxFromPi_preserves.map_eq, Measure.map_map (fromBox c f i p).continuous.measurable
    boxFromPi_preserves.measurable, fromBox_matrix]
  exact h.map_eq

/-- Lebesgue measure in the new orthonormal coordinates pushes forward to the
old box volume multiplied by the frame volume density at the center. -/
theorem normalPoint_measure (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) {p : BoxSpace}
    (hp : p ∈ box) : MeasurePreserving (normalPoint c f i p) volume
      (ENNReal.ofReal (f.boxDensity (c.chart i) p) • volume) := by
  let d := f.boxDensity (c.chart i) p
  have hd : 0 < d := frame_boxDensity_pos f (c.smooth i) (box_in_double hp)
  let e := (normalChange c f i hp).symm.toHomeomorph.toMeasurableEquiv
  have h : MeasurePreserving e volume (ENNReal.ofReal d⁻¹ • volume) := fromBox_measure c f i hp
  have hinv := ((h.symm e).smul_measure (ENNReal.ofReal d))
  rw [smul_smul, ← ENNReal.ofReal_mul hd.le, mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one, one_smul] at hinv
  let : (volume : Measure BoxSpace).IsAddLeftInvariant :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℂ)).IsAddLeftInvariant
  exact ((measurePreserving_add_left (volume : Measure BoxSpace) p).smul_measure (ENNReal.ofReal d)).comp hinv

/-- Ratio of the physical densities at the chart point and at the center. -/
def normalDensity (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) (p : BoxSpace)
    (z : ThreeSpace) : ℝ :=
  f.boxDensity (c.chart i) (normalPoint c f i p z) / f.boxDensity (c.chart i) p

/-- Smoothness through the closure of the original box gives uniform control
even for centers approaching its boundary. -/
private theorem density_smoothAt (c : BoxCover I M) (f : Frame I M) (i : Fin c.size)
    {q : BoxSpace} (hq : q ∈ closedBall 0 2) : ContDiffAt ℝ ∞ (f.boxDensity (c.chart i)) q := by
  let A := coframeMatrix c f i
  have hA (j k : Fin 3) : ContDiffAt ℝ ∞ (fun v => A v j k) q :=
    (smooth_chartCovector c f i j hq).clm_apply contDiffAt_const
  have hd : ContDiffAt ℝ ∞ (fun v => (A v).det) q := by
    simp_rw [Matrix.det_fin_three]
    fun_prop (disch := solve_by_elim)
  exact hd.abs (abs_pos.mp (frame_boxDensity_pos f (c.smooth i) hq))

omit [FiniteDimensional ℝ E] in
theorem normalDensity_one (c : BoxCover I M) (f : Frame I M) (i : Fin c.size)
    {p : BoxSpace} (hp : p ∈ box) : normalDensity c f i p 0 = 1 := by
  simp [normalDensity, normalPoint, (frame_boxDensity_pos f (c.smooth i) (box_in_double hp)).ne']

theorem normalDensity_error (c : BoxCover I M) (f : Frame I M) :
    ∃ C ≥ (1 : ℝ), ∀ i p, p ∈ box → ∀ z, normalPoint c f i p z ∈ box →
      |normalDensity c f i p z - 1| ≤ C * ‖toBox c f i p‖ * ‖z‖ := by
  let d (i : Fin c.size) := f.boxDensity (c.chart i)
  obtain ⟨L,hL,hder⟩ := chart_norms d (fun i _ hq => density_smoothAt c f i hq)
  obtain ⟨U,hU,hinv⟩ := chart_norms (fun i x => (d i x)⁻¹) (fun i _ hq =>
    (density_smoothAt c f i hq).inv (frame_boxDensity_pos f (c.smooth i) hq).ne')
  refine ⟨L*U, one_le_mul_of_one_le_of_one_le hL hU, fun i p hp z hz => ?_⟩
  let q := normalPoint c f i p z
  have hq : q ∈ box := hz
  have hdp := frame_boxDensity_pos f (c.smooth i) (box_in_double hp)
  have hconv : Convex ℝ box := box_ball ▸ convex_ball 0 1
  have hlip : ‖d i q - d i p‖ ≤ L * ‖q-p‖ :=
    hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (density_smoothAt c f i (box_in_double hy)).differentiableAt (by simp))
      (fun y hy => (hder i y (box_in_double hy)).2) hp hq
  have hdisp : ‖q-p‖ ≤ ‖toBox c f i p‖ * ‖z‖ := by
    simpa [q,normalPoint] using (toBox c f i p).le_opNorm z
  calc
    _ = ‖d i q - d i p‖ * ‖(d i p)⁻¹‖ := by
      rw [← norm_mul]
      congr 1
      change d i q / d i p - 1 = _
      field_simp [show d i p ≠ 0 from hdp.ne']
    _ ≤ (L * (‖toBox c f i p‖*‖z‖))*U := mul_le_mul
      (hlip.trans (mul_le_mul_of_nonneg_left hdisp (zero_le_one.trans hL)))
      (hinv i p (box_in_double hp)).1 (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Trace
