-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/Bounds/ReferenceDerivatives.lean, DifferentialGeometry/Geometry/Curvature/Bounds/MetricDerivatives.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/PullbackCurvatureDerivativeBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/SourceCurvatureDerivativeBounds.lean, DifferentialGeometry/Geometry/Operator/Hessian/Trace/NormBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/ScalarHessian.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Curvature/IndexCoefficients.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/SourceIndexCoefficientBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.ConnectionDifference
import Submission.DG.Geometry.Curvature.Relowering
import Submission.DG.Geometry.Metric.Convergence.Metric.TensorError
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import Submission.DG.Geometry.Connection.DifferenceJets
import Submission.DG.Geometry.Connection.MixedDerivativeBounds
import Submission.DG.Geometry.Metric.Tensor.CompactBounds
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.DerivativeBounds
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.PullbackMetricEquivalence
import Submission.DG.Geometry.Metric.Convergence.Metric.CompactEquivalence
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.PointedPullbackExtensions
import Submission.DG.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
import Submission.DG.Geometry.Connection.MetricTrace.Iterated
import Submission.DG.Geometry.Operator.Hessian.IteratedCovariantDerivative
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Regularity
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/Bounds/ReferenceDerivatives.lean ======
section



noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle Set
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor (metricTraceFirstTwoField)
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Tensor
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem exists_iter_cov_metric_trace_first_two_bound (r k : ℕ) :
    ∃ C > 0, ∀ (G : SmoothRiemannianMetric I M)
      (T : Tensor0SField (I := I) (M := M) ∞ (r + 2)) (x : M),
      Real.sqrt (normSq0S G x (r + k)
        (iterCov G r (metricTraceFirstTwoField G T) k x)) ≤
      C * Real.sqrt (normSq0S G x ((r + 2) + k)
        (iterCov G (r + 2) T k x)) := by
  let D : ℝ := (Module.finrank ℝ E : ℝ) ^ ((r + k) + 2)
  refine ⟨1 + Real.sqrt D, by positivity, ?_⟩
  intro G T x
  have h := Real.sqrt_le_sqrt (norm_sq_iter_cov_metric_trace_first_two_le G T k x)
  change _ ≤ Real.sqrt (D * normSq0S G x ((r + 2) + k)
    (iterCov G (r + 2) T k x)) at h
  rw [Real.sqrt_mul (by dsimp only [D]; positivity : 0 ≤ D)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg D])
    (Real.sqrt_nonneg _))

private theorem jet_add_le (G : SmoothRiemannianMetric I M)
    {r : ℕ} (T V : Tensor0SField (I := I) (M := M) ∞ r) (j : ℕ) (x : M) :
    Real.sqrt (normSq0S G x (r + j) (iterCov G r (T + V) j x)) ≤
      Real.sqrt (normSq0S G x (r + j) (iterCov G r T j x)) +
        Real.sqrt (normSq0S G x (r + j) (iterCov G r V j x)) := by
  rw [iterCov_add]
  exact DifferentialGeometry.Tensor0SBundle.sqrt_normSq0S_add_le G x (r + j) _ _

private theorem jet_sub_le (G : SmoothRiemannianMetric I M)
    {r : ℕ} (T V : Tensor0SField (I := I) (M := M) ∞ r) (j : ℕ) (x : M) :
    Real.sqrt (normSq0S G x (r + j) (iterCov G r (T - V) j x)) ≤
      Real.sqrt (normSq0S G x (r + j) (iterCov G r T j x)) +
        Real.sqrt (normSq0S G x (r + j) (iterCov G r V j x)) := by
  rw [iterCov_sub]
  exact DifferentialGeometry.Tensor0SBundle.sqrt_normSq0S_sub_le G x (r + j) _ _

theorem exists_iterCov_rm04Section_connection_bound [BoundarylessManifold I M] (j : ℕ) :
    ∃ C > 0, ∀ (G g : SmoothRiemannianMetric I M) (x : M),
      let L := metricLoweredConnectionDifferenceField G g
      let S := CovariantDerivative.rm04Section G (metricCov g) (metricCov_smooth g)
      Real.sqrt (normSq0S G x (4 + j) (iterCov G 4 S j x)) ≤
        Real.sqrt (normSq0S G x (4 + j) (iterCov G 4 (metricRm04 G) j x)) +
          2 * Real.sqrt (normSq0S G x (3 + (j + 1)) (iterCov G 3 L (j + 1) x)) +
          2 * C * ∑ c ∈ Finset.range (j + 1), (j.choose c : ℝ) *
            Real.sqrt (normSq0S G x (3 + c) (iterCov G 3 L c x)) *
            Real.sqrt (normSq0S G x (3 + (j - c)) (iterCov G 3 L (j - c) x)) := by
  obtain ⟨C, hC, htrace⟩ := exists_iter_cov_metric_trace_first_two_bound (I := I) (M := M) 4 j
  refine ⟨C, hC, ?_⟩
  intro G g x
  dsimp only
  obtain ⟨e₁, e₂, e₃, e₄, he⟩ := exists_rm04Section_connection_difference (I := I) (M := M)
  let L := metricLoweredConnectionDifferenceField G g
  let D := covStep G 3 L
  let P := tensor0SFieldProduct ∞ L L
  let Q := metricTraceFirstTwoField G (Tensor0SField.domDomCongr ∞ e₄ P)
  let T₁ := Tensor0SField.domDomCongr ∞ e₁ D
  let T₂ := Tensor0SField.domDomCongr ∞ e₂ D
  let T₃ := Tensor0SField.domDomCongr ∞ e₃ Q
  let N (T : Tensor0SField (I := I) (M := M) ∞ 4) :=
    Real.sqrt (normSq0S G x (4 + j) (iterCov G 4 T j x))
  obtain ⟨b, hb⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis G x
  have hi := metricInverseInBasis_identity_of_orthonormal G b hb
  have hperm (e : Fin 4 ≃ Fin 4) (T : Tensor0SField (I := I) (M := M) ∞ 4) :
      N (Tensor0SField.domDomCongr ∞ e T) = N T := by
    dsimp only [N]
    rw [normSq0S_iterCov_domDomCongr G e T j x b hi]
  have h₁ : N T₁ = N D := hperm e₁ D
  have h₂ : N T₂ = N D := hperm e₂ D
  have h₃ : N T₃ = N Q := hperm e₃ Q
  have hD : N D = Real.sqrt (normSq0S G x (3 + (j + 1)) (iterCov G 3 L (j + 1) x)) := by
    dsimp only [N, D]
    rw [← normSq0S_iterCov_shift G L j x b hi]
  have hQ := htrace G (Tensor0SField.domDomCongr ∞ e₄ P) x
  rw [normSq0S_iterCov_domDomCongr G e₄ P j x b hi] at hQ
  have hP := iterCov_product_sqrtNormSq_le G x b hi j L L
  have hQ' := hQ.trans (mul_le_mul_of_nonneg_left hP hC.le)
  have ha := jet_sub_le G ((metricRm04 G + T₁ - T₂) + Q) T₃ j x
  have hb' := jet_add_le G (metricRm04 G + T₁ - T₂) Q j x
  have hc := jet_sub_le G (metricRm04 G + T₁) T₂ j x
  have hd := jet_add_le G (metricRm04 G) T₁ j x
  change N (metricRm04 G + T₁ - T₂ + Q - T₃) ≤ N (metricRm04 G + T₁ - T₂ + Q) + N T₃ at ha
  change N (metricRm04 G + T₁ - T₂ + Q) ≤ N (metricRm04 G + T₁ - T₂) + N Q at hb'
  change N (metricRm04 G + T₁ - T₂) ≤ N (metricRm04 G + T₁) + N T₂ at hc
  change N (metricRm04 G + T₁) ≤ N (metricRm04 G) + N T₁ at hd
  rw [h₁] at hd
  rw [h₂] at hc
  rw [h₃] at ha
  have hout : N (metricRm04 G + T₁ - T₂ + Q - T₃) ≤ N (metricRm04 G) + 2 * N D + 2 * N Q := by
    linarith only [ha, hb', hc, hd]
  rw [he G g]
  change N (metricRm04 G + T₁ - T₂ + Q - T₃) ≤ _
  rw [hD] at hout
  change N Q ≤ _ at hQ'
  dsimp only [N] at hout hQ'
  linarith only [hout, hQ']

theorem exists_iterCov_rm04Section_uniform_bound [BoundarylessManifold I M] (j : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ C > 0, ∀ (G g : SmoothRiemannianMetric I M) (x : M),
      Real.sqrt (normSq0S G x (4 + j) (iterCov G 4 (metricRm04 G) j x)) ≤ b →
      (∀ s ≤ j + 1, Real.sqrt (normSq0S G x (3 + s)
        (iterCov G 3 (metricLoweredConnectionDifferenceField G g) s x)) ≤ a) →
      Real.sqrt (normSq0S G x (4 + j)
        (iterCov G 4 (CovariantDerivative.rm04Section G (metricCov g) (metricCov_smooth g)) j x)) ≤ C := by
  obtain ⟨K, hK, he⟩ := exists_iterCov_rm04Section_connection_bound (I := I) (M := M) j
  let F : ℝ := ∑ c ∈ Finset.range (j + 1), (j.choose c : ℝ)
  refine ⟨1 + b + 2 * a + 2 * K * (F * a ^ 2), by dsimp only [F]; positivity, ?_⟩
  intro G g x hR hL
  have h := he G g x
  dsimp only at h
  let L := metricLoweredConnectionDifferenceField G g
  have hs : (∑ c ∈ Finset.range (j + 1), (j.choose c : ℝ) *
      Real.sqrt (normSq0S G x (3 + c) (iterCov G 3 L c x)) *
      Real.sqrt (normSq0S G x (3 + (j - c)) (iterCov G 3 L (j - c) x))) ≤ F * a ^ 2 := by
    calc
      _ ≤ ∑ c ∈ Finset.range (j + 1), (j.choose c : ℝ) * a ^ 2 := by
        apply Finset.sum_le_sum
        intro c hc
        have hcj : c ≤ j + 1 := (Finset.mem_range.mp hc).le
        have hc' := hL c hcj
        have hd' := hL (j - c) (by omega)
        calc
          _ ≤ (j.choose c : ℝ) * a * a := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg _)) hd'
              (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ha)
          _ = (j.choose c : ℝ) * a ^ 2 := by ring
      _ = F * a ^ 2 := by rw [Finset.sum_mul]
  have hs' := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * K)
  have ht := hL (j + 1) le_rfl
  linarith only [h, hR, ht, hs']

theorem exists_iterCov_metricRm04_relowering_bound (k : ℕ) :
    ∃ C > 0, ∀ (G g : SmoothRiemannianMetric I M) (x : M),
      let S := CovariantDerivative.rm04Section G (metricCov g) (metricCov_smooth g)
      Real.sqrt (normSq0S G x (4 + k) (iterCov G 4 (metricRm04 g) k x)) ≤
        C * ∑ c ∈ Finset.range (k + 1), (k.choose c : ℝ) *
          Real.sqrt (normSq0S G x (4 + c) (iterCov G 4 S c x)) *
          Real.sqrt (normSq0S G x (2 + (k - c))
            (iterCov G 2 (metricTensorField g) (k - c) x)) := by
  obtain ⟨C, hC, htrace⟩ := exists_iter_cov_metric_trace_first_two_bound (I := I) (M := M) 4 k
  refine ⟨C, hC, ?_⟩
  intro G g x
  dsimp only
  obtain ⟨e, he⟩ := exists_metricRm04_relowering (I := I) (M := M)
  let S := CovariantDerivative.rm04Section G (metricCov g) (metricCov_smooth g)
  let P := tensor0SFieldProduct ∞ S (metricTensorField g)
  have ht := htrace G (Tensor0SField.domDomCongr ∞ e P) x
  rw [← he G g] at ht
  obtain ⟨b, hb⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis G x
  have hi := metricInverseInBasis_identity_of_orthonormal G b hb
  rw [normSq0S_iterCov_domDomCongr G e P k x b hi] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    (iterCov_product_sqrtNormSq_le G x b hi k S (metricTensorField g)) hC.le)

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Bounds/ReferenceDerivatives.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/Bounds/MetricDerivatives.lean ======
section



noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle Set
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Tensor
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem finite_bound (A : ℕ → ℝ) (hA : ∀ s, 0 ≤ A s) (j : ℕ) :
    ∃ a > 0, ∀ s ≤ j, A s ≤ a := by
  have hn := Finset.sum_nonneg (s := Finset.range (j + 1)) (fun s _ => hA s)
  refine ⟨1 + ∑ s ∈ Finset.range (j + 1), A s, by linarith, ?_⟩
  intro s hs
  have h := Finset.single_le_sum (s := Finset.range (j + 1)) (fun t _ => hA t)
    (Finset.mem_range.mpr (by omega : s < j + 1))
  linarith

private theorem lowered_curvature_bound
    (j : ℕ) (ell B A : ℝ) (hell : 0 < ell) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∃ C > 0, ∀ (G g : SmoothRiemannianMetric I M) (x : M),
      (∀ v : TangentSpace I x, ell * G.inner x v v ≤ g.inner x v v) →
      (∀ s ≤ j + 2, metricCovDerivNorm s g G x ≤ B) →
      Real.sqrt (normSq0S G x (4 + j) (iterCov G 4 (metricRm04 G) j x)) ≤ A →
      Real.sqrt (normSq0S G x (4 + j)
        (iterCov G 4
          (CovariantDerivative.rm04Section G (metricCov g) (metricCov_smooth g)) j x)) ≤ C := by
  obtain ⟨a, ha, hconnection⟩ :=
    exists_connection_difference_derivatives_bound (I := I) (M := M)
      (j + 1) ell B hell hB
  obtain ⟨C, hC, hbound⟩ :=
    exists_iterCov_rm04Section_uniform_bound (I := I) (M := M) j a A ha.le hA
  refine ⟨C, hC, ?_⟩
  intro G g x hl hj hR
  exact hbound G g x hR
    (fun s hs => hconnection G g x hl (fun t _ ht => hj t (by omega)) s hs)

omit [BoundarylessManifold I M] in
private theorem metric_tensor_jet_bound (G g : SmoothRiemannianMetric I M)
    (x : M) (s : ℕ) (B : ℝ) (hj : metricCovDerivNorm s g G x ≤ B) :
    Real.sqrt (normSq0S G x (2 + s)
      (iterCov G 2 (metricTensorField g) s x)) ≤ B := by
  obtain ⟨b, hb⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis G x
  have hi := metricInverseInBasis_identity_of_orthonormal G b hb
  rw [← metricCovDerivNorm_eq_iterCov g G s b hi]
  exact hj

theorem exists_pos_bound_reference_curvature_derivative_of_metric_jets
    (j : ℕ) (ell B A : ℝ) (hell : 0 < ell) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∃ C > 0, ∀ (G g : SmoothRiemannianMetric I M) (x : M),
      (∀ v : TangentSpace I x, ell * G.inner x v v ≤ g.inner x v v) →
      (∀ s ≤ j + 2, metricCovDerivNorm s g G x ≤ B) →
      (∀ s ≤ j, Real.sqrt (normSq0S G x (4 + s)
        (iterCov G 4 (metricRm04 G) s x)) ≤ A) →
      Real.sqrt (normSq0S G x (4 + j) (iterCov G 4 (metricRm04 g) j x)) ≤ C := by
  choose P hP hPb using fun s : ℕ =>
    lowered_curvature_bound (I := I) (M := M) s ell B A hell hB hA
  obtain ⟨K, hK, hbound⟩ :=
    exists_iterCov_metricRm04_relowering_bound (I := I) (M := M) j
  let S : ℝ := ∑ c ∈ Finset.range (j + 1), (j.choose c : ℝ) * P c * B
  have hS : 0 ≤ S := Finset.sum_nonneg fun c _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hP c).le) hB
  refine ⟨1 + K * S, by positivity, ?_⟩
  intro G g x hl hj hR
  have h := hbound G g x
  dsimp only at h
  have hs : (∑ c ∈ Finset.range (j + 1), (j.choose c : ℝ) *
      Real.sqrt (normSq0S G x (4 + c)
        (iterCov G 4
          (CovariantDerivative.rm04Section G (metricCov g) (metricCov_smooth g)) c x)) *
      Real.sqrt (normSq0S G x (2 + (j - c))
        (iterCov G 2 (metricTensorField g) (j - c) x))) ≤ S := by
    apply Finset.sum_le_sum
    intro c hc
    have hcj : c ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hc)
    have hp := hPb c G g x hl (fun s hs => hj s (by omega)) (hR c hcj)
    have hm := metric_tensor_jet_bound G g x (j - c) B (hj (j - c) (by omega))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) hm
      (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hP c).le)
  have hs' := mul_le_mul_of_nonneg_left hs hK.le
  linarith only [h, hs']

theorem exists_pos_bound_intrinsic_curvature_derivative_of_metric_jets
    (j : ℕ) (L B A : ℝ) (hL : 1 ≤ L) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∃ C > 0, ∀ (G g : SmoothRiemannianMetric I M) (x : M),
      (∀ v : TangentSpace I x,
        L⁻¹ * G.inner x v v ≤ g.inner x v v ∧
          g.inner x v v ≤ L * G.inner x v v) →
      (∀ s ≤ j + 2, metricCovDerivNorm s g G x ≤ B) →
      (∀ s ≤ j, Real.sqrt (normSq0S G x (4 + s)
        (iterCov G 4 (metricRm04 G) s x)) ≤ A) →
      Real.sqrt (normSq0S g x (4 + j) (iterCov g 4 (metricRm04 g) j x)) ≤ C := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hell : 0 < L⁻¹ := inv_pos.mpr hLp
  choose P hP hPb using fun s : ℕ =>
    exists_pos_bound_reference_curvature_derivative_of_metric_jets
      (I := I) (M := M) s L⁻¹ B A hell hB hA
  obtain ⟨a, ha, haB⟩ :=
    exists_connection_difference_derivatives_bound (I := I) (M := M) j L⁻¹ B hell hB
  obtain ⟨b, hb, hbB⟩ := finite_bound P (fun s => (hP s).le) j
  obtain ⟨K, hK, hmixed⟩ :=
    exists_mixed_iterCov_bound (I := I) (M := M) 4 j (by norm_num) a b ha.le hb.le
  refine ⟨1 + Real.sqrt (L ^ (4 + j)) * K, by positivity, ?_⟩
  intro G g x hequiv hj hR
  have hl (v : TangentSpace I x) := (hequiv v).1
  have hconnection (s : ℕ) (hs : s < j) :
      Real.sqrt (normSq0S G x (3 + s)
        (iterCov G 3 (metricLoweredConnectionDifferenceField G g) s x)) ≤ a :=
    haB G g x hl (fun t _ ht => hj t (by omega)) s hs.le
  have hreference (s : ℕ) (hs : s ≤ j) :
      Real.sqrt (normSq0S G x (4 + s) (iterCov G 4 (metricRm04 g) s x)) ≤ b :=
    (hPb s G g x hl (fun t ht => hj t (by omega))
      (fun t ht => hR t (ht.trans hs))).trans (hbB s hs)
  have ht := hmixed G g (metricRm04 g) x hconnection hreference j 0 (by omega)
  change Real.sqrt (normSq0S G x (4 + j) (iterCov g 4 (metricRm04 g) j x)) ≤ K at ht
  have hn := sqrt_normSq0S_le_of_metric_equiv G g x (4 + j) hL hequiv
    (iterCov g 4 (metricRm04 g) j x)
  have hm := mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg (L ^ (4 + j)))
  linarith only [hn, hm]

theorem exists_pos_bound_intrinsic_curvature_derivative_on_compact_of_metric_jets
    (G : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K)
    (j : ℕ) (L B : ℝ) (hL : 1 ≤ L) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ (g : SmoothRiemannianMetric I M) (x : M), x ∈ K →
      (∀ v : TangentSpace I x,
        L⁻¹ * G.inner x v v ≤ g.inner x v v ∧
          g.inner x v v ≤ L * G.inner x v v) →
      (∀ s ≤ j + 2, metricCovDerivNorm s g G x ≤ B) →
      Real.sqrt (normSq0S g x (4 + j) (iterCov g 4 (metricRm04 g) j x)) ≤ C := by
  choose P hP hPb using fun s : ℕ =>
    exists_pos_bound_iterCov_on_compact G (metricRm04 G) s hK
  obtain ⟨A, hA, hAb⟩ := finite_bound P (fun s => (hP s).le) j
  obtain ⟨C, hC, hbound⟩ :=
    exists_pos_bound_intrinsic_curvature_derivative_of_metric_jets
      (I := I) (M := M) j L B A hL hB hA.le
  refine ⟨C, hC, ?_⟩
  intro g x hx hequiv hj
  exact hbound G g x hequiv hj (fun s hs => (hPb s x hx).trans (hAb s hs))

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Bounds/MetricDerivatives.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/PullbackCurvatureDerivativeBounds.lean ======
section



noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Bundle Set
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : PointedFlowSeq (I := I)} {P : PointedRiemannianManifold (I := I)}
  {subseq : ℕ → ℕ}

theorem FlowMetricConvergenceData.exists_eventually_intrinsic_curvature_derivative_bound
    (Φ : PointedCGHMaps (I := I) X P subseq)
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    {a b : ℝ} (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc htgt a b)
    (hG : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      MetricFamilySmoothOn X.D co.gInf)
    (hreg : Icc a b ⊆ X.D.regular)
    (hboundary : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      BoundarylessManifold I P.M)
    {K : Set P.M} (hK : letI : TopologicalSpace P.M := P.topology; IsCompact K)
    (j : ℕ) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Icc a b, ∀ x ∈ K,
      Real.sqrt (normSq0S (gSeqExt Φ R bf hsrc htgt (co.φ k) t) x (4 + j)
        (iterCov (gSeqExt Φ R bf hsrc htgt (co.φ k) t) 4
          (metricRm04 (gSeqExt Φ R bf hsrc htgt (co.φ k) t)) j x)) ≤ C := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : BoundarylessManifold I P.M := hboundary
  obtain ⟨J, hJ, N₁, hN₁⟩ :=
    FlowMetricConvergenceData.exists_eventually_metricCovDerivNorm_bound
      Φ R bf hsrc htgt co hG hreg hK (j + 2)
  have hcarrier : Icc a b ⊆ X.D.carrier := fun _ ht => X.D.regular_subset (hreg ht)
  obtain ⟨L, hL, hlimit⟩ :=
    exists_metric_uniform_equivalent_on_compact_of_metricFamilySmoothOn
      co.gInf hG isCompact_Icc hcarrier hK R
  obtain ⟨N₂, hN₂⟩ :=
    FlowMetricConvergenceData.exists_eventually_metricUniformEquivalentOn
      Φ R bf hsrc htgt co hK hL hlimit
  have h2L : 1 ≤ 2 * L := by linarith
  obtain ⟨C, hC, hbound⟩ :=
    exists_pos_bound_intrinsic_curvature_derivative_on_compact_of_metric_jets
      R hK j (2 * L) J h2L hJ.le
  refine ⟨C, hC, max N₁ N₂, ?_⟩
  intro k hk t ht x hx
  have hk₁ : N₁ ≤ k := (le_max_left _ _).trans hk
  have hk₂ : N₂ ≤ k := (le_max_right _ _).trans hk
  exact hbound (gSeqExt Φ R bf hsrc htgt (co.φ k) t) x hx
    ((hN₂ k hk₂ t ht).2 x hx) (fun s hs => hN₁ k hk₁ t ht s hs x hx)

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/PullbackCurvatureDerivativeBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/SourceCurvatureDerivativeBounds.lean ======
section



noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)}
  {subseq : ℕ → ℕ}

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem eventually_curvDerivNorm_gSeqExt_eq
    (Φ : PointedCGHMaps (I := I) X P subseq)
    (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    {K : Set P.M} (hK : IsCompact K) :
    ∀ᶠ i in atTop, ∀ t : ℝ, ∀ j : ℕ, ∀ x ∈ K,
      curvDerivNorm j (gSeqExt Φ R bf hsrc htgt i t) x =
        curvDerivNorm j ((X.term (subseq i)).S.base.metric t) (Φ.map i x) := by
  filter_upwards [eventually_gSeqExt_eq_pullback Φ R bf hsrc htgt K hK] with i hi
  obtain ⟨U, hU, hKU, hUΦ, hmetric⟩ := hi
  intro t j x hx
  have heq := curvDerivNorm_eq_of_local_pullback
    (gSeqExt Φ R bf hsrc htgt i t) ((X.term (subseq i)).S.base.metric t)
    (Φ.partialDiffeomorph i) ⟨U, hU⟩ hUΦ (hmetric t) j ⟨x, hKU hx⟩
  exact heq

theorem FlowMetricConvergenceData.exists_eventually_curvDerivNorm_bound
    (Φ : PointedCGHMaps (I := I) X P subseq)
    (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    {a b : ℝ} (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc htgt a b)
    (hG : MetricFamilySmoothOn X.D co.gInf)
    (hreg : Icc a b ⊆ X.D.regular) (hboundary : BoundarylessManifold I P.M)
    {K : Set P.M} (hK : IsCompact K) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Icc a b, ∀ x ∈ K,
      curvDerivNorm j (gSeqExt Φ R bf hsrc htgt (co.φ k) t) x ≤ C := by
  obtain ⟨C, hC, N, hbound⟩ :=
    FlowMetricConvergenceData.exists_eventually_intrinsic_curvature_derivative_bound
      Φ R bf hsrc htgt co hG hreg hboundary hK j
  refine ⟨C, hC, N, ?_⟩
  intro k hk t ht x hx
  rw [curvDerivNorm, curvDerivNormSq, curvCovDeriv_normSq_eq]
  exact hbound k hk t ht x hx

theorem FlowMetricConvergenceData.exists_eventually_source_curvDerivNorm_bound
    (Φ : PointedCGHMaps (I := I) X P subseq)
    (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    {a b : ℝ} (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc htgt a b)
    (hG : MetricFamilySmoothOn X.D co.gInf)
    (hreg : Icc a b ⊆ X.D.regular) (hboundary : BoundarylessManifold I P.M)
    {K : Set P.M} (hK : IsCompact K) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Icc a b, ∀ x ∈ K,
      curvDerivNorm j ((X.term (subseq (co.φ k))).S.base.metric t)
        (Φ.map (co.φ k) x) ≤ C := by
  obtain ⟨C, hC, N₁, hbound⟩ :=
    FlowMetricConvergenceData.exists_eventually_curvDerivNorm_bound
      Φ R bf hsrc htgt co hG hreg hboundary hK j
  have heq := co.strictMono.tendsto_atTop.eventually
    (eventually_curvDerivNorm_gSeqExt_eq Φ R bf hsrc htgt hK)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 heq
  refine ⟨C, hC, max N₁ N₂, ?_⟩
  intro k hk t ht x hx
  have hk₁ : N₁ ≤ k := (le_max_left _ _).trans hk
  have hk₂ : N₂ ≤ k := (le_max_right _ _).trans hk
  rw [← hN₂ k hk₂ t j x hx]
  exact hbound k hk₁ t ht x hx

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/SourceCurvatureDerivativeBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/Hessian/Trace/NormBounds.lean ======
section



noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem normSq_hessian_metricTrace_le
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 2) (x : M) :
    normSq0S g x 2
      (hessianSec (I := I) (leviCivitaConnectionOfMetric g)
        (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g)
        (fun y => metricTracePair0SAt g (A y)) (trace02_smooth g A) x) ≤
      (Module.finrank ℝ E : ℝ) ^ 4 * normSq0S g x 4 (iterCov g 2 A 2 x) := by
  let B := metricTraceFirstTwoField g A
  have hB : ∀ y, B y Fin.elim0 = metricTracePair0SAt g (A y) := by
    intro y
    dsimp only [B]
    rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
      traceFirstTwo_elim0]
  have heq := iterCov_zeroTensor_two_eq_hessianSec g B
    (fun y => metricTracePair0SAt g (A y)) (trace02_smooth g A) hB
  have hbound := iterCov_metricTrace_normSq_le g A 2 x
  change normSq0S g x 2 (iterCov g 0 B 2 x) ≤
    (Module.finrank ℝ E : ℝ) ^ 4 * normSq0S g x 4 (iterCov g 2 A 2 x) at hbound
  rw [heq] at hbound
  exact hbound

theorem sqrt_normSq_hessian_metricTrace_le
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 2) (x : M) :
    Real.sqrt (normSq0S g x 2
      (hessianSec (I := I) (leviCivitaConnectionOfMetric g)
        (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g)
        (fun y => metricTracePair0SAt g (A y)) (trace02_smooth g A) x)) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S g x 4 (iterCov g 2 A 2 x)) := by
  have hbound := Real.sqrt_le_sqrt (normSq_hessian_metricTrace_le g A x)
  have hp : (Module.finrank ℝ E : ℝ) ^ 4 = ((Module.finrank ℝ E : ℝ) ^ 2) ^ 2 := by
    ring
  rwa [hp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)] at hbound

end DifferentialGeometry.Geometry.Operator
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Hessian/Trace/NormBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/ScalarHessian.lean ======
section



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem normSq_scalarHess_le_second_curvature
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) :
    normSq0S (S.base.metric t) x 2
      (hessianSec (I := I) (S.base.connection t)
        (metricCov_smooth (S.base.metric t))
        (S.scalar t) (scalarSmoothOfSolution S t) x) ≤
      (Module.finrank ℝ E : ℝ) ^ 10 * nablaKRm04NormSqIntrinsic S 2 t x := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let g := S.base.metric t
  let Ric := metricRicci (I := I) g
  have hHess := normSq_hessian_metricTrace_le g Ric x
  have hRic := ricTower_normSq_le S t 2 x
  change normSq0S g x 4 (iterCov g 2 Ric 2 x) ≤
    (Module.finrank ℝ E : ℝ) ^ 6 * nablaKRm04NormSqIntrinsic S 2 t x at hRic
  change normSq0S g x 2
      (hessianSec (I := I) (S.base.connection t)
        (metricCov_smooth g) (S.scalar t) (scalarSmoothOfSolution S t) x) ≤
    (Module.finrank ℝ E : ℝ) ^ 4 * normSq0S g x 4 (iterCov g 2 Ric 2 x) at hHess
  calc
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 4 * normSq0S g x 4 (iterCov g 2 Ric 2 x) := hHess
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 4 *
        ((Module.finrank ℝ E : ℝ) ^ 6 * nablaKRm04NormSqIntrinsic S 2 t x) :=
      mul_le_mul_of_nonneg_left hRic (by positivity)
    _ = _ := by ring

theorem sqrt_normSq_scalarHess_le_second_curvature
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) :
    Real.sqrt (normSq0S (S.base.metric t) x 2
      (hessianSec (I := I) (S.base.connection t)
        (metricCov_smooth (S.base.metric t))
        (S.scalar t) (scalarSmoothOfSolution S t) x)) ≤
      (Module.finrank ℝ E : ℝ) ^ 5 *
        Real.sqrt (nablaKRm04NormSqIntrinsic S 2 t x) := by
  have hbound := Real.sqrt_le_sqrt (normSq_scalarHess_le_second_curvature S t x)
  have hp : (Module.finrank ℝ E : ℝ) ^ 10 = ((Module.finrank ℝ E : ℝ) ^ 5) ^ 2 := by
    ring
  rwa [hp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hbound

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/ScalarHessian.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Curvature/IndexCoefficients.lean ======
section


noncomputable section
namespace DifferentialGeometry.PDE.RicciFlow
open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : RealTimeInterval}

private theorem ricciTower_eq_totalNabla
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) :
    ricCovTower (I := I) (S.base.metric t) (S.base.metric t) 1 x =
      totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (S.base.connection t)
        (S.ricci t) x := by
  change totalNabla0S (𝕜 := ℝ) (I := I) 2
      (leviCivitaConnectionOfMetric (I := I) (S.base.metric t))
      (metricRicci (I := I) (S.base.metric t)) _ x =
    totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (S.base.connection t)
      (S.ricci t) x
  rfl

theorem sqrt_nablaRicci_le_of_curvDerivNorm
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) (B : ℝ)
    (hjet : curvDerivNorm (I := I) (M := M) 1 (S.base.metric t) x ≤ B) :
    Real.sqrt (normSq0S (I := I) (S.base.metric t) x 3
      (totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (S.base.connection t)
        (S.ricci t) x)) ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) * B := by
  have hsq := ricTower_normSq_le (I := I) S t 1 x
  rw [ricciTower_eq_totalNabla (I := I) S t x] at hsq
  have hsq' :
      Real.sqrt (normSq0S (I := I) (S.base.metric t) x 3
        (totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (S.base.connection t)
          (S.ricci t) x)) ≤
        Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5 *
          nablaKRm04NormSqIntrinsic S 1 t x) :=
    Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (by positivity)] at hsq'
  have hjet' : Real.sqrt (nablaKRm04NormSqIntrinsic S 1 t x) ≤ B := by
    have heq := curvNormSq_eq (I := I) S 1 t x
    change Real.sqrt (curvDerivNormSq (I := I) (M := M) 1 (S.base.metric t) x) ≤ B at hjet
    rw [heq] at hjet
    exact hjet
  exact hsq'.trans (mul_le_mul_of_nonneg_left hjet' (Real.sqrt_nonneg _))

theorem sqrt_scalarHess_le_of_curvDerivNorm
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) (B : ℝ)
    (hjet : curvDerivNorm (I := I) (M := M) 2 (S.base.metric t) x ≤ B) :
    Real.sqrt (normSq0S (I := I) (S.base.metric t) x 2
      (hessianSec (I := I) (S.base.connection t)
        (metricCov_smooth (I := I) (S.base.metric t))
        (S.scalar t) (scalarSmoothOfSolution S t) x)) ≤
      (Module.finrank ℝ E : ℝ) ^ 5 * B := by
  have hbase := sqrt_normSq_scalarHess_le_second_curvature (I := I) S t x
  have hjet' : Real.sqrt (nablaKRm04NormSqIntrinsic S 2 t x) ≤ B := by
    have heq := curvNormSq_eq (I := I) S 2 t x
    change Real.sqrt (curvDerivNormSq (I := I) (M := M) 2 (S.base.metric t) x) ≤ B at hjet
    rw [heq] at hjet
    exact hjet
  exact hbase.trans (mul_le_mul_of_nonneg_left hjet' (by positivity))

theorem sqrt_rm04_le_of_curvDerivNorm
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) (B : ℝ)
    (hjet : curvDerivNorm (I := I) (M := M) 0 (S.base.metric t) x ≤ B) :
    Real.sqrt (normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x)) ≤ B := by
  have heq := curvNormSq_eq (I := I) S 0 t x
  change Real.sqrt (curvDerivNormSq (I := I) (M := M) 0 (S.base.metric t) x) ≤ B at hjet
  rw [heq] at hjet
  simpa only [nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero] using hjet

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Curvature/IndexCoefficients.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/SourceIndexCoefficientBounds.lean ======
section



noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)}
  {subseq : ℕ → ℕ}

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem FlowMetricConvergenceData.exists_eventually_source_index_norm_bounds_on_time_interval
    (Φ : PointedCGHMaps (I := I) X P subseq)
    (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (htgt : TargetIsSigmaCompact Φ)
    {a b : ℝ} (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc htgt a b)
    (hG : MetricFamilySmoothOn X.D co.gInf)
    (hreg : Icc a b ⊆ X.D.regular)
    (hboundary : BoundarylessManifold I P.M)
    {K : Set P.M} (hK : IsCompact K) :
    ∃ K₀ C N : ℝ, 0 < K₀ ∧ 0 ≤ C ∧ 0 ≤ N ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let S := (X.term (subseq (co.φ k))).S
      ∀ t ∈ Icc a b, ∀ x ∈ Φ.map (co.φ k) '' K,
        Real.sqrt (normSq0S (S.base.metric t) x 4
          (S.base.rm04 t x)) ≤ K₀ ∧
        Real.sqrt (normSq0S (S.base.metric t) x 2
          (hessianSec (I := I) (S.base.connection t)
            (metricCov_smooth (I := I) (S.base.metric t))
            (S.scalar t) (scalarSmoothOfSolution S t) x)) ≤ C ∧
        Real.sqrt (normSq0S (S.base.metric t) x 3
          (totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (S.base.connection t)
            (S.ricci t) x)) ≤ N := by
  obtain ⟨B₀, hB₀, k₀, hzero⟩ :=
    FlowMetricConvergenceData.exists_eventually_source_curvDerivNorm_bound
      Φ R bf hsrc htgt co hG hreg hboundary hK 0
  obtain ⟨B₁, hB₁, k₁, hone⟩ :=
    FlowMetricConvergenceData.exists_eventually_source_curvDerivNorm_bound
      Φ R bf hsrc htgt co hG hreg hboundary hK 1
  obtain ⟨B₂, hB₂, k₂, htwo⟩ :=
    FlowMetricConvergenceData.exists_eventually_source_curvDerivNorm_bound
      Φ R bf hsrc htgt co hG hreg hboundary hK 2
  refine ⟨B₀, (Module.finrank ℝ E : ℝ) ^ 5 * B₂,
    Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) * B₁,
    hB₀, by positivity, by positivity, max k₀ (max k₁ k₂), ?_⟩
  intro k hk
  dsimp only
  intro t ht x hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hk₀ : k₀ ≤ k := (le_max_left _ _).trans hk
  have hk₁ : k₁ ≤ k := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hk
  have hk₂ : k₂ ≤ k := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hk
  refine ⟨sqrt_rm04_le_of_curvDerivNorm _ _ _ B₀ (hzero k hk₀ t ht y hy), ?_, ?_⟩
  · exact sqrt_scalarHess_le_of_curvDerivNorm _ _ _ B₂ (htwo k hk₂ t ht y hy)
  · exact sqrt_nablaRicci_le_of_curvDerivNorm _ _ _ B₁ (hone k hk₁ t ht y hy)


theorem FlowMetricConvergenceData.exists_eventually_source_index_norm_bounds
    (Φ : PointedCGHMaps (I := I) X P subseq)
    (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (htgt : TargetIsSigmaCompact Φ)
    (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc htgt (-1) (-1 / 4))
    (hG : MetricFamilySmoothOn X.D co.gInf)
    (hreg : Icc (-1 : ℝ) (-1 / 4) ⊆ X.D.regular)
    (hboundary : BoundarylessManifold I P.M)
    {K : Set P.M} (hK : IsCompact K) :
    ∃ K₀ C N : ℝ, 0 < K₀ ∧ 0 ≤ C ∧ 0 ≤ N ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let S := (X.term (subseq (co.φ k))).S
      ∀ s ∈ Icc (1 / 2 : ℝ) 1, ∀ x ∈ Φ.map (co.φ k) '' K,
        Real.sqrt (normSq0S (S.base.metric (0 - s ^ 2)) x 4
          (S.base.rm04 (0 - s ^ 2) x)) ≤ K₀ ∧
        Real.sqrt (normSq0S (S.base.metric (0 - s ^ 2)) x 2
          (hessianSec (I := I) (S.base.connection (0 - s ^ 2))
            (metricCov_smooth (I := I) (S.base.metric (0 - s ^ 2)))
            (S.scalar (0 - s ^ 2)) (scalarSmoothOfSolution S (0 - s ^ 2)) x)) ≤ C ∧
        Real.sqrt (normSq0S (S.base.metric (0 - s ^ 2)) x 3
          (totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (S.base.connection (0 - s ^ 2))
            (S.ricci (0 - s ^ 2)) x)) ≤ N := by
  obtain ⟨K₀, C, N, hK₀, hC, hN, k₀, hbound⟩ :=
    FlowMetricConvergenceData.exists_eventually_source_index_norm_bounds_on_time_interval
      Φ R bf hsrc htgt co hG hreg hboundary hK
  refine ⟨K₀, C, N, hK₀, hC, hN, k₀, ?_⟩
  intro k hk
  dsimp only
  intro s hs x hx
  have htime : 0 - s ^ 2 ∈ Icc (-1 : ℝ) (-1 / 4) := by
    have hs0 : 0 ≤ s := by linarith [hs.1]
    have hlow := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2) hs.1
    have hhigh := mul_self_le_mul_self hs0 hs.2
    constructor <;> nlinarith only [hlow, hhigh]
  exact hbound k hk (0 - s ^ 2) htime x hx

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/SourceIndexCoefficientBounds.lean ======
