-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/SharpCovectorPerturbation.lean, DifferentialGeometry/Geometry/Curvature/RicciTraceEstimate.lean, DifferentialGeometry/Geometry/Curvature/RicciUniformPerturbation.lean, DifferentialGeometry/Geometry/Curvature/RicciSharpUniformPerturbation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Convergence.Metric.UniformEquivalence
import Submission.DG.Geometry.Operator.Gradient.Basic
import Submission.DG.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import Submission.DG.Geometry.Curvature.Bounds.RicciOperatorNorm
import Submission.DG.Geometry.Metric.PointwiseInner.Bounds
import Submission.DG.Geometry.Curvature.RiemannPerturbation
import Submission.DG.Geometry.Curvature.CurvatureOperator.Identities.Ricci

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/SharpCovectorPerturbation.lean ======
section


noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Metric

theorem metricSharp_difference_bound_of_covector_difference
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g gRef : SmoothRiemannianMetric I M) (x : M)
    (α β : TangentSpace I x →ₗ[ℝ] ℝ) (δ η : ℝ) (hδ : δ < 1) (hη : 0 ≤ η)
    (hmetric : metricDerivNorm (I := I) 0 g gRef gRef x ≤ δ)
    (hcovector : ∀ v : TangentSpace I x,
      |α v - β v| ≤ η * Real.sqrt (gRef.inner x v v)) :
    let b := metricSharp gRef x β
    let d := metricSharp g x α - b
    Real.sqrt (gRef.inner x d d) ≤
      (η + δ * Real.sqrt (gRef.inner x b b)) / (1 - δ) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  dsimp only
  let b := metricSharp gRef x β
  let d := metricSharp g x α - b
  let D := Real.sqrt (gRef.inner x d d)
  let B := Real.sqrt (gRef.inner x b b)
  have hδ0 : 0 ≤ δ := (Real.sqrt_nonneg _).trans hmetric
  have hpos : 0 < 1 - δ := by linarith
  have hnn (v : TangentSpace I x) : 0 ≤ gRef.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (gRef.pos x v hv).le
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hDs : D ^ 2 = gRef.inner x d d := Real.sq_sqrt (hnn d)
  have hbound (v w : TangentSpace I x) :
      |g.inner x v w - gRef.inner x v w| ≤
        δ * Real.sqrt (gRef.inner x v v) * Real.sqrt (gRef.inner x w w) := by
    apply (metricDifference_abs_le g gRef gRef x v w).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmetric (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have heq : g.inner x d d = α d - β d + gRef.inner x b d - g.inner x b d := by
    change g.inner x (metricSharp g x α - b) d = _
    rw [map_sub (g.inner x), sub_apply, inner_metricSharp]
    rw [show gRef.inner x b d = β d from inner_metricSharp gRef x β d]
    ring
  have hu : g.inner x d d ≤ (η + δ * B) * D := by
    rw [heq]
    have hm := (abs_le.mp (hbound b d)).1
    have hc := (abs_le.mp (hcovector d)).2
    change -(δ * B * D) ≤ g.inner x b d - gRef.inner x b d at hm
    change α d - β d ≤ η * D at hc
    nlinarith
  have hl : (1 - δ) * D ^ 2 ≤ g.inner x d d := by
    have h := (abs_le.mp (hbound d d)).1
    change -(δ * D * D) ≤ g.inner x d d - gRef.inner x d d at h
    rw [← hDs] at h
    nlinarith
  change D ≤ (η + δ * B) / (1 - δ)
  by_cases hz : D = 0
  · rw [hz]
    positivity
  · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hz)
    have he : (1 - δ) * D ≤ η + δ * B := by
      apply (mul_le_mul_iff_of_pos_right hDpos).mp
      nlinarith [hl.trans hu]
    rw [le_div_iff₀ hpos]
    nlinarith

end DifferentialGeometry.Geometry.Metric
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/SharpCovectorPerturbation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/RicciTraceEstimate.lean ======
section


noncomputable section
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

theorem abs_ricci_difference_le_of_riemann_difference
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M]
    (g h gRef : SmoothRiemannianMetric I M) (x : M) (C : ℝ)
    (hR : ∀ u v w : TangentSpace I x,
      let d := riemannOp (LeviCivita g) x u v w - riemannOp (LeviCivita h) x u v w
      Real.sqrt (gRef.inner x d d) ≤
        C * Real.sqrt (gRef.inner x u u) * Real.sqrt (gRef.inner x v v) *
          Real.sqrt (gRef.inner x w w)) (v w : TangentSpace I x) :
    |ricciTensor g x v w - ricciTensor h x v w| ≤
      (Module.finrank ℝ E : ℝ) * C *
        Real.sqrt (gRef.inner x v v) * Real.sqrt (gRef.inner x w w) := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis gRef x
  have hinv := metricInverseInBasis_of_orthonormal gRef b hb
  let A := ricciEndo g x v w - ricciEndo h x v w
  have htrace : ricciTensor g x v w - ricciTensor h x v w =
      ∑ i, b.repr (A (b i)) i := by
    rw [ricciTensor_apply, ricciTensor_apply, ← map_sub,
      LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    rfl
  rw [htrace]
  calc
    _ ≤ ∑ i, |b.repr (A (b i)) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (TangentSpace I x)),
        C * Real.sqrt (gRef.inner x v v) * Real.sqrt (gRef.inner x w w) := by
      apply Finset.sum_le_sum
      intro i _
      have hu : gRef.inner x (b i) (b i) = 1 := by simpa only [ite_true] using hb i i
      have hrepr : b.repr (A (b i)) i = gRef.inner x (A (b i)) (b i) := by
        rw [basis_repr_eq_sum_inv_inner gRef x b _ hinv]
        simp [identityInvMetric, diagonalInvMetric]
      rw [hrepr]
      have hcs := DifferentialGeometry.SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic gRef x (A (b i)) (b i)
      rw [hu, Real.sqrt_one, mul_one] at hcs
      apply hcs.trans
      have hd := hR (b i) v w
      rw [hu, Real.sqrt_one, mul_one] at hd
      exact hd
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl]
      ring

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RicciTraceEstimate.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/RicciUniformPerturbation.lean ======
section


noncomputable section
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.Geometry.Curvature

theorem abs_ricci_difference_bound_of_small_metric_derivatives
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M]
    (g gRef : SmoothRiemannianMetric I M) (x : M) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (hsmall : ∀ k : ℕ, k ≤ 2 → metricDerivNorm k g gRef gRef x ≤ ε)
    (v w : TangentSpace I x) :
    |ricciTensor g x v w - ricciTensor gRef x v w| ≤
      240 * (Module.finrank ℝ E : ℝ) * ε *
        Real.sqrt (gRef.inner x v v) * Real.sqrt (gRef.inner x w w) := by
  have h := abs_ricci_difference_le_of_riemann_difference g gRef gRef x (240 * ε)
    (riemann_difference_bound_of_small_metric_derivatives g gRef x ε hε hsmall) v w
  convert h using 1
  ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

theorem ricciTensor_lower_bound_of_small_metric_derivatives
    (g G : SmoothRiemannianMetric I M) (x : M) {ε κ c : ℝ}
    (hε : ε ≤ 1 / 2) (hc : 0 ≤ c)
    (hsmall : ∀ k : ℕ, k ≤ 2 → metricDerivNorm k g G G x ≤ ε)
    (hRic : ∀ v : TangentSpace I x, κ * G.inner x v v ≤ ricciTensor G x v v)
    (hbudget : c * (1 + ε) + 240 * (Module.finrank ℝ E : ℝ) * ε ≤ κ)
    (v : TangentSpace I x) : c * g.inner x v v ≤ ricciTensor g x v v := by
  have hdiff := abs_ricci_difference_bound_of_small_metric_derivatives g G x ε hε hsmall v v
  rw [mul_assoc, Real.mul_self_sqrt (metric_inner_self_nonneg G x v)] at hdiff
  have hmetric := (metricDifference_abs_le g G G x v v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hsmall 0 (by norm_num))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  rw [mul_assoc, Real.mul_self_sqrt (metric_inner_self_nonneg G x v)] at hmetric
  have hm : g.inner x v v ≤ (1 + ε) * G.inner x v v := by
    linarith [(abs_le.mp hmetric).2]
  have hcm := mul_le_mul_of_nonneg_left hm hc
  have hb := mul_le_mul_of_nonneg_right hbudget (metric_inner_self_nonneg G x v)
  have hR := hRic v
  nlinarith [(abs_le.mp hdiff).1]

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RicciUniformPerturbation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/RicciSharpUniformPerturbation.lean ======
section


noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Curvature

theorem ricciSharp_difference_bound_of_small_metric_derivatives
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M]
    (g gRef : SmoothRiemannianMetric I M) (x : M) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (hsmall : ∀ k : ℕ, k ≤ 2 → metricDerivNorm k g gRef gRef x ≤ ε)
    (v : TangentSpace I x) :
    let b := ricciSharp gRef x v
    let d := ricciSharp g x v - b
    Real.sqrt (gRef.inner x d d) ≤
      (240 * (Module.finrank ℝ E : ℝ) * ε * Real.sqrt (gRef.inner x v v) +
        ε * Real.sqrt (gRef.inner x b b)) / (1 - ε) := by
  have hε0 : 0 ≤ ε := (Real.sqrt_nonneg _).trans (hsmall 0 (by norm_num))
  exact DifferentialGeometry.Geometry.Metric.metricSharp_difference_bound_of_covector_difference
    g gRef x (ricciTensor g x v).toLinearMap (ricciTensor gRef x v).toLinearMap ε
    (240 * (Module.finrank ℝ E : ℝ) * ε * Real.sqrt (gRef.inner x v v))
    (by linarith) (by positivity) (hsmall 0 (by norm_num))
    (abs_ricci_difference_bound_of_small_metric_derivatives g gRef x ε hε hsmall v)

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RicciSharpUniformPerturbation.lean ======
