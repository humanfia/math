-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/SharpPerturbation.lean, DifferentialGeometry/Geometry/Gradient/CylinderPerturbation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Convergence.Metric.UniformEquivalence
import Submission.DG.Geometry.Operator.Gradient.Basic
import Submission.DG.Geometry.Metric.Cylinder
import Submission.DG.Geometry.Metric.RestrictedCylinderAxis
import Submission.DG.Geometry.Metric.Coordinates.InnerExpansion
import Submission.DG.Geometry.Metric.LengthPerturbation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/SharpPerturbation.lean ======
section


noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Metric

theorem metricSharp_difference_bound
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    (g gRef : SmoothRiemannianMetric I M) (x : M)
    (α : TangentSpace I x →ₗ[ℝ] ℝ) (δ : ℝ) (hδ : δ < 1)
    (hsmall : metricDerivNorm (I := I) 0 g gRef gRef x ≤ δ) :
    let a := metricSharp gRef x α
    let d := metricSharp g x α - a
    Real.sqrt (gRef.inner x d d) ≤
      δ / (1 - δ) * Real.sqrt (gRef.inner x a a) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  dsimp only
  let a := metricSharp gRef x α
  let d := metricSharp g x α - a
  change Real.sqrt (gRef.inner x d d) ≤ δ / (1 - δ) * Real.sqrt (gRef.inner x a a)
  have hδ0 : 0 ≤ δ := (Real.sqrt_nonneg _).trans hsmall
  have hpos : 0 < 1 - δ := by linarith
  have hnn (v : TangentSpace I x) : 0 ≤ gRef.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (gRef.pos x v hv).le
  let D := Real.sqrt (gRef.inner x d d)
  let A := Real.sqrt (gRef.inner x a a)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hDs : D ^ 2 = gRef.inner x d d := Real.sq_sqrt (hnn d)
  have hbound (v w : TangentSpace I x) :
      |g.inner x v w - gRef.inner x v w| ≤
        δ * Real.sqrt (gRef.inner x v v) * Real.sqrt (gRef.inner x w w) := by
    apply (metricDifference_abs_le g gRef gRef x v w).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have heq : g.inner x d d = gRef.inner x a d - g.inner x a d := by
    change g.inner x (metricSharp g x α - a) d = _
    rw [map_sub (g.inner x), sub_apply, inner_metricSharp]
    rw [show gRef.inner x a d = α d from inner_metricSharp gRef x α d]
  have hu : g.inner x d d ≤ δ * A * D := by
    rw [heq]
    have h := (abs_le.mp (hbound a d)).1
    change -(δ * A * D) ≤ g.inner x a d - gRef.inner x a d at h
    linarith
  have hl : (1 - δ) * D ^ 2 ≤ g.inner x d d := by
    have h := (abs_le.mp (hbound d d)).1
    change -(δ * D * D) ≤ g.inner x d d - gRef.inner x d d at h
    rw [← hDs] at h
    nlinarith
  by_cases hzero : D = 0
  · change D ≤ δ / (1 - δ) * A
    rw [hzero]
    positivity
  · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hzero)
    have hlin : (1 - δ) * D ≤ δ * A := by
      apply (mul_le_mul_iff_of_pos_right hDpos).mp
      nlinarith [hl.trans hu]
    change D ≤ δ / (1 - δ) * A
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    nlinarith

end DifferentialGeometry.Geometry.Metric
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/SharpPerturbation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Gradient/CylinderPerturbation.lean ======
section


noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Gradient

theorem gradFun_height_close_to_axis
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    (gRef : SmoothRiemannianMetric I M)
    (g : SmoothRiemannianMetric (I.prod 𝓘(ℝ)) (M × ℝ)) (x : M × ℝ)
    (δ : ℝ) (hδ : δ ≤ 1 / 2)
    (hsmall : metricDerivNorm 0 g (cylinderMetric gRef) (cylinderMetric gRef) x ≤ δ) :
    let d := gradFun g Prod.snd x - cylinderAxis x
    Real.sqrt ((cylinderMetric gRef).inner x d d) ≤ 2 * δ := by
  have h := metricSharp_difference_bound g (cylinderMetric gRef) x
    (mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ) Prod.snd x).toLinearMap δ (by linarith) hsmall
  change Real.sqrt ((cylinderMetric gRef).inner x
    (gradFun g Prod.snd x - gradFun (cylinderMetric gRef) Prod.snd x)
    (gradFun g Prod.snd x - gradFun (cylinderMetric gRef) Prod.snd x)) ≤
      δ / (1 - δ) * Real.sqrt ((cylinderMetric gRef).inner x
        (gradFun (cylinderMetric gRef) Prod.snd x) (gradFun (cylinderMetric gRef) Prod.snd x)) at h
  rw [gradFun_height_eq_cylinderAxis, cylinderMetric_axis_unit, Real.sqrt_one, mul_one] at h
  apply h.trans
  have hδ0 : 0 ≤ δ := (Real.sqrt_nonneg _).trans hsmall
  rw [div_le_iff₀ (by linarith : 0 < 1 - δ)]
  nlinarith

theorem gradFun_restricted_height_close_to_axis
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (gRef : SmoothRiemannianMetric I M) (O : TopologicalSpace.Opens (M × ℝ))
    (g : SmoothRiemannianMetric (I.prod 𝓘(ℝ)) O) (x : O)
    (δ : ℝ) (hδ : δ ≤ 1 / 2)
    (hsmall : metricDerivNorm 0 g ((cylinderMetric gRef).restrictOpen O)
      ((cylinderMetric gRef).restrictOpen O) x ≤ δ) :
    let d := gradFun g (fun y : O ↦ (y : M × ℝ).2) x - restrictedCylinderAxis O x
    Real.sqrt (((cylinderMetric gRef).restrictOpen O).inner x d d) ≤ 2 * δ := by
  let f : O → ℝ := fun y ↦ (y : M × ℝ).2
  let g₀ := (cylinderMetric gRef).restrictOpen O
  have h := metricSharp_difference_bound g g₀ x
    (mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ) f x).toLinearMap δ (by linarith) hsmall
  change Real.sqrt (g₀.inner x (gradFun g f x - gradFun g₀ f x)
      (gradFun g f x - gradFun g₀ f x)) ≤
    δ / (1 - δ) * Real.sqrt (g₀.inner x (gradFun g₀ f x) (gradFun g₀ f x)) at h
  have haxis : gradFun g₀ f x = restrictedCylinderAxis O x :=
    gradFun_restricted_height_eq_restrictedCylinderAxis gRef O x
  rw [haxis, restrictedCylinderAxis_unit, Real.sqrt_one, mul_one] at h
  apply h.trans
  have hδ0 : 0 ≤ δ := (Real.sqrt_nonneg _).trans hsmall
  rw [div_le_iff₀ (by linarith : 0 < 1 - δ)]
  nlinarith

theorem sqrt_inner_sub_gradFun_restricted_height_le
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (gRef : SmoothRiemannianMetric I M) (O : TopologicalSpace.Opens (M × ℝ))
    (g : SmoothRiemannianMetric (I.prod 𝓘(ℝ)) O) (x : O)
    (ε : ℝ) (hε : ε ≤ 1 / 2)
    (hsmall : metricDerivNorm 0 g ((cylinderMetric gRef).restrictOpen O)
      ((cylinderMetric gRef).restrictOpen O) x ≤ ε)
    (w : TangentSpace (I.prod 𝓘(ℝ)) x) (r : ℝ)
    (hw : Real.sqrt (((cylinderMetric gRef).restrictOpen O).inner x
      (w - restrictedCylinderAxis O x) (w - restrictedCylinderAxis O x)) ≤ r) :
    let d := w - gradFun g (fun y : O ↦ (y : M × ℝ).2) x
    Real.sqrt (g.inner x d d) ≤ Real.sqrt (1 + ε) * (r + 2 * ε) := by
  let g₀ := (cylinderMetric gRef).restrictOpen O
  let a := gradFun g (fun y : O ↦ (y : M × ℝ).2) x
  let v := restrictedCylinderAxis (I := I) O x
  have ha : Real.sqrt (g₀.inner x (a - v) (a - v)) ≤ 2 * ε :=
    gradFun_restricted_height_close_to_axis gRef O g x ε hε hsmall
  have hneg : Real.sqrt (g₀.inner x (v - a) (v - a)) =
      Real.sqrt (g₀.inner x (a - v) (a - v)) := by
    rw [show v - a = -(a - v) by abel]
    simp only [map_neg, neg_apply, neg_neg]
  have hmodel : Real.sqrt (g₀.inner x (w - a) (w - a)) ≤ r + 2 * ε := by
    have ht := DifferentialGeometry.Geometry.Riemannian.sqrt_inner_add_le g₀ x (w - v) (v - a)
    rw [sub_add_sub_cancel, hneg] at ht
    exact ht.trans (add_le_add hw ha)
  exact (sqrt_inner_comparison_of_metric_difference g g₀ x ε (by linarith) hsmall (w - a)).2.trans
    (mul_le_mul_of_nonneg_left hmodel (Real.sqrt_nonneg _))

end DifferentialGeometry.Geometry.Gradient
end
end
-- ====== end DifferentialGeometry/Geometry/Gradient/CylinderPerturbation.lean ======
