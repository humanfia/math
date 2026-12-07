-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Variation/Field/FiniteRegularity.lean, DifferentialGeometry/Geometry/Connection/ParallelTransport/Derivative/NormComparison.lean, DifferentialGeometry/Geometry/Connection/ParallelTransport/Derivative/AccelerationPairing.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/NormalizedSecondVariation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/NormBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/ReferenceSecondDerivative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/ReferenceFieldSecondDerivative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Exponential.Variation.Radial
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Jacobi.Regularized
import Submission.DG.Geometry.Metric.Coordinates.InnerExpansion
import Submission.DG.Geometry.Metric.PointwiseInner.Bounds
import Submission.DG.Geometry.Comparison.Variation.EndpointAccelerationGerm
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.MovingEndpointSecondVariation
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.Integrability
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/Field/FiniteRegularity.lean ======
section



noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open Bundle Manifold
open scoped ContDiff Manifold Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

theorem varField_contMDiff
    {m n : ℕ∞ω} (f : ℝ → ℝ → M)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I n
      (fun p : ℝ × ℝ ↦ f p.1 p.2)) (hmn : m + 1 ≤ n) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent m
      (fun t ↦ (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (f 0 t) (mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f u t) 0 (1 : ℝ)) :
          TangentBundle I M)) := by
  have hf' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n (fun p : ℝ × ℝ ↦ f p.1 p.2) := by
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  have hn : (1 : ℕ∞ω) ≤ n :=
    (le_add_of_nonneg_left (show (0 : ℕ∞ω) ≤ m from zero_le)).trans hmn
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hn)
  have hunit : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent m
      (fun t : ℝ ↦ (TotalSpace.mk' (ℝ × ℝ)
        (E := (TangentSpace 𝓘(ℝ, ℝ × ℝ) : (ℝ × ℝ) → Type _))
        (0, t) (1, 0) : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) := by
    intro t
    rw [Bundle.contMDiffAt_totalSpace]
    have hbase : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) m
        (fun t : ℝ ↦ ((0 : ℝ), t)) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    refine ⟨hbase t, ?_⟩
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const (c := ((1, 0) : ℝ × ℝ)))
  have hfield (t : ℝ) :
      (mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f u t) 0 (1 : ℝ) : E) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ ↦ f p.1 p.2)
          (0, t) (1, 0) := by
    have hinc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun u : ℝ ↦ (u, t)) :=
      (contDiff_id.prodMk contDiff_const).contMDiff
    have hc := mfderiv_comp (0 : ℝ) (hf'.mdifferentiable hn0 (0, t))
      (hinc.mdifferentiable (by simp) 0)
    have hd : fderiv ℝ (fun u : ℝ ↦ (u, t)) 0 =
        ContinuousLinearMap.inl ℝ ℝ ℝ :=
      (hasFDerivAt_prodMk_left (0 : ℝ) t).fderiv
    rw [mfderiv_eq_fderiv, hd] at hc
    exact congrArg (fun A ↦ A (1 : ℝ)) hc
  have heq :
      (fun t ↦ (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (f 0 t) (mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f u t) 0 (1 : ℝ)) :
          TangentBundle I M)) =
      tangentMap 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ ↦ f p.1 p.2) ∘
        (fun t : ℝ ↦ (TotalSpace.mk' (ℝ × ℝ)
          (E := (TangentSpace 𝓘(ℝ, ℝ × ℝ) : (ℝ × ℝ) → Type _))
          (0, t) (1, 0) : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) := by
    funext t
    apply TotalSpace.ext
    · rfl
    · exact heq_of_eq (hfield t)
  rw [heq]
  exact (hf'.contMDiff_tangentMap hmn).comp hunit

theorem IsSmoothVariation.varField_contMDiff
    {f : ℝ → ℝ → M} (hf : IsSmoothVariation (I := I) f)
    {m : ℕ∞ω} (hm : m ≤ 7) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent m
      (fun t ↦ (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (f 0 t) (mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f u t) 0 (1 : ℝ)) :
          TangentBundle I M)) := by
  have hmn : m + 1 ≤ (8 : ℕ∞ω) := by
    calc
      m + 1 ≤ 7 + 1 := by
        simpa only [add_comm] using (_root_.add_le_add_right hm 1)
      _ = 8 := by norm_num
  exact DifferentialGeometry.Geometry.Riemannian.Variation.varField_contMDiff
    (n := 8) f hf hmn

end DifferentialGeometry.Geometry.Riemannian.Variation

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/Field/FiniteRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelTransport/Derivative/NormComparison.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

theorem covDerivAlong_norm_le_of_metric_comparison
    (g h : SmoothRiemannianMetric I M) (gamma : ℝ → M)
    (Y : ∀ t, TangentSpace I (gamma t)) (t : ℝ)
    (hgamma : MDifferentiableAt 𝓘(ℝ, ℝ) I gamma t)
    {Lambda : ℝ} (hLambda : 0 ≤ Lambda)
    (hmetric : ∀ z : TangentSpace I (gamma t),
      h.inner (gamma t) z z ≤ Lambda * g.inner (gamma t) z z) :
    Real.sqrt (h.inner (gamma t)
      (covDerivAlong h gamma Y t) (covDerivAlong h gamma Y t)) ≤
      Real.sqrt Lambda *
        (Real.sqrt (g.inner (gamma t)
          (covDerivAlong g gamma Y t) (covDerivAlong g gamma Y t)) +
        Real.sqrt (g.inner (gamma t)
          (CovariantDerivative.difference (metricCov h) (metricCov g) (gamma t)
            (Y t) (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ)))
          (CovariantDerivative.difference (metricCov h) (metricCov g) (gamma t)
            (Y t) (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ))))) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let A : TangentSpace I (gamma t) :=
    CovariantDerivative.difference (metricCov h) (metricCov g) (gamma t)
      (Y t) (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ))
  have hdecomp : covDerivAlong h gamma Y t = covDerivAlong g gamma Y t + A := by
    have hd := covAlong_diff h g gamma Y t hgamma
    change covDerivAlong h gamma Y t - covDerivAlong g gamma Y t = A at hd
    exact (sub_eq_iff_eq_add.mp hd).trans (add_comm _ _)
  calc
    _ ≤ Real.sqrt (Lambda * g.inner (gamma t)
        (covDerivAlong h gamma Y t) (covDerivAlong h gamma Y t)) :=
      Real.sqrt_le_sqrt (hmetric _)
    _ = Real.sqrt Lambda * Real.sqrt (g.inner (gamma t)
        (covDerivAlong h gamma Y t) (covDerivAlong h gamma Y t)) :=
      Real.sqrt_mul hLambda _
    _ ≤ _ := by
      rw [hdecomp]
      exact mul_le_mul_of_nonneg_left
        (sqrt_inner_add_le g (gamma t) (covDerivAlong g gamma Y t) A)
        (Real.sqrt_nonneg _)

theorem covDerivAlong_norm_le_of_connection_bound
    (g h : SmoothRiemannianMetric I M) (gamma : ℝ → M)
    (Y : ∀ t, TangentSpace I (gamma t)) (t : ℝ)
    (hgamma : MDifferentiableAt 𝓘(ℝ, ℝ) I gamma t)
    {Lambda A Q V W : ℝ} (hLambda : 0 ≤ Lambda) (hA : 0 ≤ A)
    (hmetric : ∀ z : TangentSpace I (gamma t),
      h.inner (gamma t) z z ≤ Lambda * g.inner (gamma t) z z)
    (hconnection : ∀ u w : TangentSpace I (gamma t),
      Real.sqrt (g.inner (gamma t)
        (CovariantDerivative.difference (metricCov h) (metricCov g) (gamma t) u w)
        (CovariantDerivative.difference (metricCov h) (metricCov g) (gamma t) u w)) ≤
        A * Real.sqrt (g.inner (gamma t) u u) * Real.sqrt (g.inner (gamma t) w w))
    (hY : Real.sqrt (g.inner (gamma t) (Y t) (Y t)) ≤ Q)
    (hvelocity : Real.sqrt (g.inner (gamma t)
      (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ))) ≤ V)
    (hderivative : Real.sqrt (g.inner (gamma t)
      (covDerivAlong g gamma Y t) (covDerivAlong g gamma Y t)) ≤ W) :
    Real.sqrt (h.inner (gamma t)
      (covDerivAlong h gamma Y t) (covDerivAlong h gamma Y t)) ≤
      Real.sqrt Lambda * (W + A * Q * V) := by
  have hQ : 0 ≤ Q := (Real.sqrt_nonneg _).trans hY
  refine (covDerivAlong_norm_le_of_metric_comparison
    g h gamma Y t hgamma hLambda hmetric).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine add_le_add hderivative ((hconnection _ _).trans ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hY hA) hvelocity
    (Real.sqrt_nonneg _) (mul_nonneg hA hQ)

end DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelTransport/Derivative/NormComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelTransport/Derivative/AccelerationPairing.lean ======
section


open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem abs_covDerivAlong_velocity_pairing_div_le_of_reference_acceleration
    (g h : SmoothRiemannianMetric I M) (beta : ℝ → M) (t : ℝ)
    (hbeta : MDifferentiableAt 𝓘(ℝ, ℝ) I beta t)
    {Λ A B D U b : ℝ} (hΛ : 0 ≤ Λ) (hA : 0 ≤ A) (hb : 0 < b)
    (hmetric : ∀ z : TangentSpace I (beta t),
      h.inner (beta t) z z ≤ Λ * g.inner (beta t) z z)
    (hconnection : ∀ u w : TangentSpace I (beta t),
      Real.sqrt (g.inner (beta t)
        (CovariantDerivative.difference (metricCov h) (metricCov g)
          (beta t) u w)
        (CovariantDerivative.difference (metricCov h) (metricCov g)
          (beta t) u w)) ≤
        A * Real.sqrt (g.inner (beta t) u u) * Real.sqrt (g.inner (beta t) w w))
    (hvelocity : Real.sqrt (g.inner (beta t)
      (mfderiv 𝓘(ℝ, ℝ) I beta t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I beta t (1 : ℝ))) ≤ B)
    (hacceleration : Real.sqrt (g.inner (beta t)
      (covDerivAlong g beta (fun s ↦ mfderiv 𝓘(ℝ, ℝ) I beta s (1 : ℝ)) t)
      (covDerivAlong g beta (fun s ↦ mfderiv 𝓘(ℝ, ℝ) I beta s (1 : ℝ)) t)) ≤ D)
    (w : TangentSpace I (beta t)) (hw : Real.sqrt (h.inner (beta t) w w) ≤ U) :
    |h.inner (beta t)
      (covDerivAlong h beta (fun s ↦ mfderiv 𝓘(ℝ, ℝ) I beta s (1 : ℝ)) t) w / (2 * b)| ≤
      (Real.sqrt Λ * (D + A * B ^ 2) * U) / (2 * b) := by
  have hbound := covDerivAlong_norm_le_of_connection_bound g h beta
    (fun s ↦ mfderiv 𝓘(ℝ, ℝ) I beta s (1 : ℝ)) t hbeta hΛ hA
    hmetric hconnection hvelocity hvelocity hacceleration
  have hpair := DifferentialGeometry.SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
    h (beta t) (covDerivAlong h beta
      (fun s ↦ mfderiv 𝓘(ℝ, ℝ) I beta s (1 : ℝ)) t) w
  have hD : 0 ≤ D := (Real.sqrt_nonneg _).trans hacceleration
  have hboundSq : Real.sqrt (h.inner (beta t)
      (covDerivAlong h beta (fun s ↦ mfderiv 𝓘(ℝ, ℝ) I beta s (1 : ℝ)) t)
      (covDerivAlong h beta (fun s ↦ mfderiv 𝓘(ℝ, ℝ) I beta s (1 : ℝ)) t)) ≤
      Real.sqrt Λ * (D + A * B ^ 2) := by
    simpa only [pow_two, mul_assoc] using hbound
  have hprod : Real.sqrt (h.inner (beta t)
      (covDerivAlong h beta (fun s ↦ mfderiv 𝓘(ℝ, ℝ) I beta s (1 : ℝ)) t)
      (covDerivAlong h beta (fun s ↦ mfderiv 𝓘(ℝ, ℝ) I beta s (1 : ℝ)) t)) *
      Real.sqrt (h.inner (beta t) w w) ≤
      (Real.sqrt Λ * (D + A * B ^ 2)) * U := by
    exact mul_le_mul hboundSq hw (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hD (mul_nonneg hA (sq_nonneg B))))
  rw [abs_div, abs_of_pos (mul_pos (by norm_num) hb)]
  apply div_le_div_of_nonneg_right _ (mul_pos (by norm_num) hb).le
  exact hpair.trans hprod

end DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelTransport/Derivative/AccelerationPairing.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/NormalizedSecondVariation.lean ======
section


open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature (RealTimeInterval)
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : RealTimeInterval}

theorem hasDerivAt_deriv_lRegularizedAction_div_of_initial_germ
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (f : ℝ → ℝ → M) (hf : IsSmoothVariation (I := I) f)
    (a b : ℝ) (hgeo : IsLRegularizedGeodesicOn S T (f 0) (uIcc a b))
    {p : M} (hinitial : (fun u ↦ f u a) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ p)
    {beta : ℝ → M} (hterminal : (fun u ↦ f u b) =ᶠ[𝓝 (0 : ℝ)] beta)
    (head : ℝ) :
    HasDerivAt
      (fun u ↦ deriv
        (fun v ↦ (head + lRegularizedAction S T (f v) a b) / (2 * b)) u)
      (lRegularizedIndex S T (f 0)
          (fun s ↦ lVelocity (I := I) (fun u ↦ f u s) 0)
          (fun s ↦ lVelocity (I := I) (fun u ↦ f u s) 0) a b / b +
        (S.base.metric (T - b ^ 2)).inner (beta 0)
          (covDerivAlong (S.base.metric (T - b ^ 2)) beta
            (fun u ↦ mfderiv 𝓘(ℝ, ℝ) I beta u (1 : ℝ)) 0)
          (lVelocity (I := I) (f 0) b) / (2 * b)) 0 := by
  have ha := centralVariationAcceleration_eq_zero_of_eventually_constant
    (I := I) (S.base.metric (T - a ^ 2)) f a p hinitial
  have hb := centralVariationAcceleration_eq_of_endpoint_germ
    (I := I) (S.base.metric (T - b ^ 2)) f b hterminal
  change covDerivAlong (S.base.metric (T - a ^ 2))
    (fun u ↦ f u a) (fun u ↦ lVelocity (I := I) (fun v ↦ f v a) u) 0 = 0 at ha
  change covDerivAlong (S.base.metric (T - b ^ 2))
      (fun u ↦ f u b) (fun u ↦ lVelocity (I := I) (fun v ↦ f v b) u) 0 =
    covDerivAlong (S.base.metric (T - b ^ 2)) beta
      (fun u ↦ mfderiv 𝓘(ℝ, ℝ) I beta u (1 : ℝ)) 0 at hb
  have hsecond := lRegularizedAction_second_variation_moving_endpoints
    S hS T f hf a b hgeo
  rw [ha, hb, hterminal.eq_of_nhds] at hsecond
  simp only [map_zero, zero_apply, sub_zero] at hsecond
  have hscaled := hsecond.div_const (2 * b)
  have hfun :
      (fun u ↦ deriv
        (fun v ↦ (head + lRegularizedAction S T (f v) a b) / (2 * b)) u) =
      (fun u ↦ deriv (fun v ↦ lRegularizedAction S T (f v) a b) u / (2 * b)) := by
    funext u
    rw [deriv_div_const, deriv_const_add]
  rw [hfun]
  apply hscaled.congr_deriv
  rw [add_div, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/NormalizedSecondVariation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/NormBounds.lean ======
section



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Tensor0SBundle
open scoped ContDiff _root_.Manifold _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : RealTimeInterval}

private theorem regularized_quadratic_le
    {d r h p q s R K C N V Q W : ℝ}
    (hd : d ≤ W ^ 2) (hr : |r| ≤ K * Q ^ 2 * V ^ 2)
    (hh : |h| ≤ C * Q ^ 2)
    (hp : |p| ≤ N * V * Q ^ 2) (hq : |q| ≤ N * V * Q ^ 2)
    (hs : |s| ≤ R) :
    (1 / 2 : ℝ) * (d - r) + s ^ 2 * h + s * (p - q - q) ≤
      (1 / 2 : ℝ) * (W ^ 2 + K * Q ^ 2 * V ^ 2) +
        R ^ 2 * C * Q ^ 2 + 3 * R * N * V * Q ^ 2 := by
  have hR : 0 ≤ R := (abs_nonneg s).trans hs
  have hsq : s ^ 2 ≤ R ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hs 2
  have hcurv : d - r ≤ W ^ 2 + K * Q ^ 2 * V ^ 2 := by
    linarith [neg_le_abs r]
  have hhess : s ^ 2 * h ≤ R ^ 2 * C * Q ^ 2 := by
    calc
      s ^ 2 * h ≤ s ^ 2 * (C * Q ^ 2) :=
        mul_le_mul_of_nonneg_left ((le_abs_self h).trans hh) (sq_nonneg s)
      _ ≤ R ^ 2 * (C * Q ^ 2) :=
        mul_le_mul_of_nonneg_right hsq ((abs_nonneg h).trans hh)
      _ = R ^ 2 * C * Q ^ 2 := by ring
  have hdiff : |p - q - q| ≤ 3 * N * V * Q ^ 2 := by
    calc
      |p - q - q| ≤ |p - q| + |q| := abs_sub _ _
      _ ≤ (|p| + |q|) + |q| := _root_.add_le_add (abs_sub p q) (le_refl |q|)
      _ ≤ 3 * N * V * Q ^ 2 := by linarith
  have hdric : s * (p - q - q) ≤ 3 * R * N * V * Q ^ 2 := by
    calc
      s * (p - q - q) ≤ |s * (p - q - q)| := le_abs_self _
      _ = |s| * |p - q - q| := abs_mul _ _
      _ ≤ R * (3 * N * V * Q ^ 2) :=
        mul_le_mul hs hdiff (abs_nonneg _) hR
      _ = 3 * R * N * V * Q ^ 2 := by ring
  linarith

theorem lRegularizedIndexIntegrand_self_le_of_norm_bounds
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ)
    (alpha : ℝ → M) (Y : ∀ s, TangentSpace I (alpha s))
    (s R K C N V Q W : ℝ)
    (hRm : Real.sqrt (normSq0S (S.base.metric (T - s ^ 2)) (alpha s) 4
      (S.base.rm04 (T - s ^ 2) (alpha s))) ≤ K)
    (hHess : Real.sqrt (normSq0S (S.base.metric (T - s ^ 2)) (alpha s) 2
      (hessianSec (I := I) (S.base.connection (T - s ^ 2))
        (metricCov_smooth (I := I) (S.base.metric (T - s ^ 2)))
        (S.scalar (T - s ^ 2)) (scalarSmoothOfSolution S (T - s ^ 2)) (alpha s))) ≤ C)
    (hRic : Real.sqrt (normSq0S (S.base.metric (T - s ^ 2)) (alpha s) 3
      (totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (S.base.connection (T - s ^ 2))
        (S.ricci (T - s ^ 2)) (alpha s))) ≤ N)
    (hA : Real.sqrt ((S.base.metric (T - s ^ 2)).inner (alpha s)
      (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s)) ≤ V)
    (hY : Real.sqrt ((S.base.metric (T - s ^ 2)).inner (alpha s) (Y s) (Y s)) ≤ Q)
    (hDY : Real.sqrt ((S.base.metric (T - s ^ 2)).inner (alpha s)
      (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha Y s)
      (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha Y s)) ≤ W)
    (hs : |s| ≤ R) :
    lRegularizedIndexIntegrand S T alpha Y Y s ≤
      (1 / 2 : ℝ) * (W ^ 2 + K * Q ^ 2 * V ^ 2) +
        R ^ 2 * C * Q ^ 2 + 3 * R * N * V * Q ^ 2 := by
  let g := S.base.metric (T - s ^ 2)
  let A := lVelocity (I := I) alpha s
  let Z := covDerivAlong (I := I) g alpha Y s
  let Hess := hessianSec (I := I) (S.base.connection (T - s ^ 2))
    (metricCov_smooth (I := I) g) (S.scalar (T - s ^ 2))
    (scalarSmoothOfSolution S (T - s ^ 2)) (alpha s)
  let dRic := totalNabla0SFun (𝕜 := ℝ) (I := I) 2
    (S.base.connection (T - s ^ 2)) (S.ricci (T - s ^ 2)) (alpha s)
  let n : TangentSpace I (alpha s) → ℝ := fun X ↦ Real.sqrt (g.inner (alpha s) X X)
  have hn (X : TangentSpace I (alpha s)) : 0 ≤ n X := Real.sqrt_nonneg _
  have hK : 0 ≤ K := (Real.sqrt_nonneg _).trans hRm
  have hC : 0 ≤ C := (Real.sqrt_nonneg _).trans hHess
  have hN : 0 ≤ N := (Real.sqrt_nonneg _).trans hRic
  have hV : 0 ≤ V := (Real.sqrt_nonneg _).trans hA
  have hAsq : n A ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (hn A) hA 2
  have hYsq : n (Y s) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (hn (Y s)) hY 2
  have hZsq : g.inner (alpha s) Z Z ≤ W ^ 2 := by
    have hDY' : Real.sqrt (g.inner (alpha s) Z Z) ≤ W := by
      simpa only [g, Z] using hDY
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hDY' 2
    rwa [Real.sq_sqrt (metric_inner_self_nonneg g (alpha s) Z)] at h
  have hr : |S.base.rm04 (T - s ^ 2) (alpha s) (vec4 (Y s) A A (Y s))| ≤
      K * Q ^ 2 * V ^ 2 := by
    have h := abs_apply_le_norm0S g (alpha s) 4
      (S.base.rm04 (T - s ^ 2) (alpha s)) (vec4 (Y s) A A (Y s))
    have heval : |S.base.rm04 (T - s ^ 2) (alpha s) (vec4 (Y s) A A (Y s))| ≤
        Real.sqrt (normSq0S g (alpha s) 4 (S.base.rm04 (T - s ^ 2) (alpha s))) *
          n (Y s) ^ 2 * n A ^ 2 := by
      change |S.base.rm04 (T - s ^ 2) (alpha s) (vec4 (Y s) A A (Y s))| ≤
        Real.sqrt (normSq0S g (alpha s) 4 (S.base.rm04 (T - s ^ 2) (alpha s))) *
          ∏ i : Fin 4, n (vec4 (Y s) A A (Y s) i) at h
      have hprod : (∏ i : Fin 4, n (vec4 (Y s) A A (Y s) i)) =
          n (Y s) ^ 2 * n A ^ 2 := by
        rw [Fin.prod_univ_four]
        change n (Y s) * n A * n A * n (Y s) = n (Y s) ^ 2 * n A ^ 2
        ring
      rw [hprod] at h
      exact h.trans_eq (mul_assoc _ _ _).symm
    exact heval.trans (mul_le_mul
      (mul_le_mul hRm hYsq (sq_nonneg _) hK) hAsq
      (sq_nonneg _) (mul_nonneg hK (sq_nonneg Q)))
  have hh : |Hess (vec2 (Y s) (Y s))| ≤ C * Q ^ 2 := by
    have h := abs_apply_le_norm0S g (alpha s) 2 Hess (vec2 (Y s) (Y s))
    have heval : |Hess (vec2 (Y s) (Y s))| ≤
        Real.sqrt (normSq0S g (alpha s) 2 Hess) * n (Y s) ^ 2 := by
      change |Hess (vec2 (Y s) (Y s))| ≤
        Real.sqrt (normSq0S g (alpha s) 2 Hess) *
          ∏ i : Fin 2, n (vec2 (Y s) (Y s) i) at h
      have hprod : (∏ i : Fin 2, n (vec2 (Y s) (Y s) i)) = n (Y s) ^ 2 := by
        rw [Fin.prod_univ_two]
        change n (Y s) * n (Y s) = n (Y s) ^ 2
        exact (pow_two _).symm
      rwa [hprod] at h
    exact heval.trans (mul_le_mul hHess hYsq (sq_nonneg _) hC)
  have hp : |dRic (vec3 A (Y s) (Y s))| ≤ N * V * Q ^ 2 := by
    have h := abs_apply_le_norm0S g (alpha s) 3 dRic (vec3 A (Y s) (Y s))
    have heval : |dRic (vec3 A (Y s) (Y s))| ≤
        Real.sqrt (normSq0S g (alpha s) 3 dRic) * n A * n (Y s) ^ 2 := by
      change |dRic (vec3 A (Y s) (Y s))| ≤
        Real.sqrt (normSq0S g (alpha s) 3 dRic) *
          ∏ i : Fin 3, n (vec3 A (Y s) (Y s) i) at h
      have hprod : (∏ i : Fin 3, n (vec3 A (Y s) (Y s) i)) =
          n A * n (Y s) ^ 2 := by
        rw [Fin.prod_univ_three]
        change n A * n (Y s) * n (Y s) = n A * n (Y s) ^ 2
        ring
      rw [hprod] at h
      exact h.trans_eq (mul_assoc _ _ _).symm
    exact heval.trans (mul_le_mul (mul_le_mul hRic hA (hn A) hN) hYsq
      (sq_nonneg _) (mul_nonneg hN hV))
  have hq : |dRic (vec3 (Y s) A (Y s))| ≤ N * V * Q ^ 2 := by
    have h := abs_apply_le_norm0S g (alpha s) 3 dRic (vec3 (Y s) A (Y s))
    have heval : |dRic (vec3 (Y s) A (Y s))| ≤
        Real.sqrt (normSq0S g (alpha s) 3 dRic) * n A * n (Y s) ^ 2 := by
      change |dRic (vec3 (Y s) A (Y s))| ≤
        Real.sqrt (normSq0S g (alpha s) 3 dRic) *
          ∏ i : Fin 3, n (vec3 (Y s) A (Y s) i) at h
      have hprod : (∏ i : Fin 3, n (vec3 (Y s) A (Y s) i)) =
          n A * n (Y s) ^ 2 := by
        rw [Fin.prod_univ_three]
        change n (Y s) * n A * n (Y s) = n A * n (Y s) ^ 2
        ring
      rw [hprod] at h
      exact h.trans_eq (mul_assoc _ _ _).symm
    exact heval.trans (mul_le_mul (mul_le_mul hRic hA (hn A) hN) hYsq
      (sq_nonneg _) (mul_nonneg hN hV))
  exact regularized_quadratic_le hZsq hr hh hp hq hs

theorem lRegularizedIndex_self_le_of_norm_bounds
    (S : SolutionOn (I := I) (M := M) D) (T a b : ℝ) (hab : a ≤ b)
    (alpha : ℝ → M) (Y : ∀ s, TangentSpace I (alpha s))
    (R K C N V Q W : ℝ)
    (hRm : ∀ s ∈ Icc a b,
      Real.sqrt (normSq0S (S.base.metric (T - s ^ 2)) (alpha s) 4
        (S.base.rm04 (T - s ^ 2) (alpha s))) ≤ K)
    (hHess : ∀ s ∈ Icc a b,
      Real.sqrt (normSq0S (S.base.metric (T - s ^ 2)) (alpha s) 2
        (hessianSec (I := I) (S.base.connection (T - s ^ 2))
          (metricCov_smooth (I := I) (S.base.metric (T - s ^ 2)))
          (S.scalar (T - s ^ 2)) (scalarSmoothOfSolution S (T - s ^ 2)) (alpha s))) ≤ C)
    (hRic : ∀ s ∈ Icc a b,
      Real.sqrt (normSq0S (S.base.metric (T - s ^ 2)) (alpha s) 3
        (totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (S.base.connection (T - s ^ 2))
          (S.ricci (T - s ^ 2)) (alpha s))) ≤ N)
    (hA : ∀ s ∈ Icc a b,
      Real.sqrt ((S.base.metric (T - s ^ 2)).inner (alpha s)
        (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s)) ≤ V)
    (hY : ∀ s ∈ Icc a b,
      Real.sqrt ((S.base.metric (T - s ^ 2)).inner (alpha s) (Y s) (Y s)) ≤ Q)
    (hDY : ∀ s ∈ Icc a b,
      Real.sqrt ((S.base.metric (T - s ^ 2)).inner (alpha s)
        (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha Y s)
        (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha Y s)) ≤ W)
    (hs : ∀ s ∈ Icc a b, |s| ≤ R)
    (hint : IntervalIntegrable (lRegularizedIndexIntegrand S T alpha Y Y) volume a b) :
    lRegularizedIndex S T alpha Y Y a b ≤
      (b - a) * ((1 / 2 : ℝ) * (W ^ 2 + K * Q ^ 2 * V ^ 2) +
        R ^ 2 * C * Q ^ 2 + 3 * R * N * V * Q ^ 2) := by
  unfold lRegularizedIndex
  calc
    (∫ s in a..b, lRegularizedIndexIntegrand S T alpha Y Y s) ≤
        ∫ _s in a..b, ((1 / 2 : ℝ) * (W ^ 2 + K * Q ^ 2 * V ^ 2) +
          R ^ 2 * C * Q ^ 2 + 3 * R * N * V * Q ^ 2) := by
      apply intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
      intro s hs'
      exact lRegularizedIndexIntegrand_self_le_of_norm_bounds S T alpha Y s R K C N V Q W
        (hRm s hs') (hHess s hs') (hRic s hs') (hA s hs') (hY s hs')
        (hDY s hs') (hs s hs')
    _ = (b - a) * ((1 / 2 : ℝ) * (W ^ 2 + K * Q ^ 2 * V ^ 2) +
        R ^ 2 * C * Q ^ 2 + 3 * R * N * V * Q ^ 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]

theorem lRegularizedIndex_self_le_of_contMDiffOn_norm_bounds
    [I.Boundaryless]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a b : ℝ) (hab : a ≤ b)
    (alpha : ℝ → M) (Y : ∀ s, TangentSpace I (alpha s))
    (R K C N V Q W : ℝ)
    (hRm : ∀ s ∈ Icc a b,
      Real.sqrt (normSq0S (S.base.metric (T - s ^ 2)) (alpha s) 4
        (S.base.rm04 (T - s ^ 2) (alpha s))) ≤ K)
    (hHess : ∀ s ∈ Icc a b,
      Real.sqrt (normSq0S (S.base.metric (T - s ^ 2)) (alpha s) 2
        (hessianSec (I := I) (S.base.connection (T - s ^ 2))
          (metricCov_smooth (I := I) (S.base.metric (T - s ^ 2)))
          (S.scalar (T - s ^ 2)) (scalarSmoothOfSolution S (T - s ^ 2)) (alpha s))) ≤ C)
    (hRic : ∀ s ∈ Icc a b,
      Real.sqrt (normSq0S (S.base.metric (T - s ^ 2)) (alpha s) 3
        (totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (S.base.connection (T - s ^ 2))
          (S.ricci (T - s ^ 2)) (alpha s))) ≤ N)
    (hA : ∀ s ∈ Icc a b,
      Real.sqrt ((S.base.metric (T - s ^ 2)).inner (alpha s)
        (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s)) ≤ V)
    (hY : ∀ s ∈ Icc a b,
      Real.sqrt ((S.base.metric (T - s ^ 2)).inner (alpha s) (Y s) (Y s)) ≤ Q)
    (hDY : ∀ s ∈ Icc a b,
      Real.sqrt ((S.base.metric (T - s ^ 2)).inner (alpha s)
        (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha Y s)
        (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha Y s)) ≤ W)
    (hs : ∀ s ∈ Icc a b, |s| ≤ R)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hseg : uIcc a b ⊆ Ω)
    (hfield : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun s ↦ (Bundle.TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (alpha s) (Y s) : TangentBundle I M)) Ω)
    (hreg : ∀ s ∈ uIcc a b, T - s ^ 2 ∈ D.regular) :
    lRegularizedIndex S T alpha Y Y a b ≤
      (b - a) * ((1 / 2 : ℝ) * (W ^ 2 + K * Q ^ 2 * V ^ 2) +
        R ^ 2 * C * Q ^ 2 + 3 * R * N * V * Q ^ 2) := by
  exact lRegularizedIndex_self_le_of_norm_bounds S T a b hab alpha Y R K C N V Q W
    hRm hHess hRic hA hY hDY hs
    (intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiffOn
      S hS T a b alpha Y Y hΩ hseg hfield hfield hreg)

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/NormBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/ReferenceSecondDerivative.lean ======
section


noncomputable section
namespace DifferentialGeometry.PDE.RicciFlow.Perelman
open Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Tensor0SBundle
open scoped ContDiff _root_.Manifold _root_.Topology
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : RealTimeInterval}

theorem deriv_deriv_lRegularizedAction_div_le_of_reference_norm_bounds
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (f : ℝ → ℝ → M) (hf : IsSmoothVariation (I := I) f)
    (a b : ℝ) (hab : a ≤ b) (hgeo : IsLRegularizedGeodesicOn S T (f 0) (uIcc a b))
    {p : M} (hinitial : (fun u ↦ f u a) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ p)
    {beta : ℝ → M} (hterminal : (fun u ↦ f u b) =ᶠ[𝓝 (0 : ℝ)] beta)
    (head : ℝ) (g : SmoothRiemannianMetric I M)
    {Λ A B L V K C N Q W R : ℝ} (hb : 0 < b)
    (hΛ : 0 ≤ Λ) (hAconn : 0 ≤ A)
    (hmetric : ∀ z : TangentSpace I (beta 0),
      (S.base.metric (T - b ^ 2)).inner (beta 0) z z ≤ Λ * g.inner (beta 0) z z)
    (hconnection : ∀ u w : TangentSpace I (beta 0),
      Real.sqrt (g.inner (beta 0)
        (CovariantDerivative.difference (metricCov (S.base.metric (T - b ^ 2)))
          (metricCov g) (beta 0) u w)
        (CovariantDerivative.difference (metricCov (S.base.metric (T - b ^ 2)))
          (metricCov g) (beta 0) u w)) ≤
        A * Real.sqrt (g.inner (beta 0) u u) * Real.sqrt (g.inner (beta 0) w w))
    (hvelocity : Real.sqrt (g.inner (beta 0)
      (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))) ≤ B)
    (hacceleration : Real.sqrt (g.inner (beta 0)
      (covDerivAlong g beta (fun s ↦ mfderiv 𝓘(ℝ, ℝ) I beta s (1 : ℝ)) 0)
      (covDerivAlong g beta (fun s ↦ mfderiv 𝓘(ℝ, ℝ) I beta s (1 : ℝ)) 0)) ≤ L)
    (hRm : ∀ s ∈ Icc a b,
      Real.sqrt (normSq0S (S.base.metric (T - s ^ 2)) (f 0 s) 4
        (S.base.rm04 (T - s ^ 2) (f 0 s))) ≤ K)
    (hHess : ∀ s ∈ Icc a b,
      Real.sqrt (normSq0S (S.base.metric (T - s ^ 2)) (f 0 s) 2
        (hessianSec (I := I) (S.base.connection (T - s ^ 2))
          (metricCov_smooth (I := I) (S.base.metric (T - s ^ 2)))
          (S.scalar (T - s ^ 2)) (scalarSmoothOfSolution S (T - s ^ 2)) (f 0 s))) ≤ C)
    (hRic : ∀ s ∈ Icc a b,
      Real.sqrt (normSq0S (S.base.metric (T - s ^ 2)) (f 0 s) 3
        (totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (S.base.connection (T - s ^ 2))
          (S.ricci (T - s ^ 2)) (f 0 s))) ≤ N)
    (hAvel : ∀ s ∈ Icc a b,
      Real.sqrt ((S.base.metric (T - s ^ 2)).inner (f 0 s)
        (lVelocity (I := I) (f 0) s) (lVelocity (I := I) (f 0) s)) ≤ V)
    (hY : ∀ s ∈ Icc a b,
      Real.sqrt ((S.base.metric (T - s ^ 2)).inner (f 0 s)
        (lVelocity (I := I) (fun u ↦ f u s) 0)
        (lVelocity (I := I) (fun u ↦ f u s) 0)) ≤ Q)
    (hDY : ∀ s ∈ Icc a b,
      Real.sqrt ((S.base.metric (T - s ^ 2)).inner (f 0 s)
        (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) (f 0)
          (fun r ↦ lVelocity (I := I) (fun u ↦ f u r) 0) s)
        (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) (f 0)
          (fun r ↦ lVelocity (I := I) (fun u ↦ f u r) 0) s)) ≤ W)
    (hs : ∀ s ∈ Icc a b, |s| ≤ R) :
    deriv (fun u ↦ deriv
      (fun v ↦ (head + lRegularizedAction S T (f v) a b) / (2 * b)) u) 0 ≤
      ((b - a) * ((1 / 2 : ℝ) * (W ^ 2 + K * Q ^ 2 * V ^ 2) +
        R ^ 2 * C * Q ^ 2 + 3 * R * N * V * Q ^ 2)) / b +
      (Real.sqrt Λ * (L + A * B ^ 2) * V) / (2 * b) := by
  have hfield := hf.varField_contMDiff (m := 2) (by norm_num)
  have htime : ∀ s ∈ uIcc a b, T - s ^ 2 ∈ D.regular :=
    fun s hs ↦ (hgeo s hs).1
  have hint := intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiff S hS T a b
    (f 0) (fun s ↦ lVelocity (I := I) (fun u ↦ f u s) 0)
    (fun s ↦ lVelocity (I := I) (fun u ↦ f u s) 0) hfield hfield htime
  have hindex := lRegularizedIndex_self_le_of_norm_bounds S T a b hab (f 0)
    (fun s ↦ lVelocity (I := I) (fun u ↦ f u s) 0) R K C N V Q W
    hRm hHess hRic hAvel hY hDY hs hint
  have hderiv := hasDerivAt_deriv_lRegularizedAction_div_of_initial_germ
    S hS T f hf a b hgeo hinitial hterminal head
  have hEq := hderiv.deriv
  rw [hEq]
  have hindexDiv : lRegularizedIndex S T (f 0)
      (fun s ↦ lVelocity (I := I) (fun u ↦ f u s) 0)
      (fun s ↦ lVelocity (I := I) (fun u ↦ f u s) 0) a b / b ≤
      ((b - a) * ((1 / 2 : ℝ) * (W ^ 2 + K * Q ^ 2 * V ^ 2) +
        R ^ 2 * C * Q ^ 2 + 3 * R * N * V * Q ^ 2)) / b := by
    exact div_le_div_of_nonneg_right hindex hb.le
  have hterminalVelocity : Real.sqrt ((S.base.metric (T - b ^ 2)).inner (beta 0)
      (lVelocity (I := I) (f 0) b) (lVelocity (I := I) (f 0) b)) ≤ V := by
    have h := hAvel b ⟨hab, le_rfl⟩
    rwa [hterminal.eq_of_nhds] at h
  have hbeta : MDifferentiableAt 𝓘(ℝ, ℝ) I beta 0 := by
    have hfEnd : ContMDiff 𝓘(ℝ, ℝ) I 8 (fun u ↦ f u b) :=
      hf.comp (contMDiff_id.prodMk contMDiff_const)
    exact (hfEnd.mdifferentiableAt (by norm_num)).congr_of_eventuallyEq hterminal.symm
  have hpair := abs_covDerivAlong_velocity_pairing_div_le_of_reference_acceleration
    g (S.base.metric (T - b ^ 2)) beta 0 hbeta hΛ hAconn hb hmetric hconnection
    hvelocity hacceleration (lVelocity (I := I) (f 0) b) hterminalVelocity
  have hpairLe :
      (S.base.metric (T - b ^ 2)).inner (beta 0)
          (covDerivAlong (S.base.metric (T - b ^ 2)) beta
            (fun u ↦ mfderiv 𝓘(ℝ, ℝ) I beta u (1 : ℝ)) 0)
          (lVelocity (I := I) (f 0) b) / (2 * b) ≤
      (Real.sqrt Λ * (L + A * B ^ 2) * V) / (2 * b) := by
    exact (le_abs_self _).trans hpair
  exact _root_.add_le_add hindexDiv hpairLe
end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/ReferenceSecondDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/ReferenceFieldSecondDerivative.lean ======
section


noncomputable section
namespace DifferentialGeometry.PDE.RicciFlow.Perelman
open Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Tensor0SBundle
open scoped ContDiff _root_.Manifold _root_.Topology
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : RealTimeInterval}

theorem deriv_deriv_lRegularizedAction_div_le_of_reference_field_norm_bounds
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (f : ℝ → ℝ → M) (hf : IsSmoothVariation (I := I) f)
    (a b : ℝ) (hab : a ≤ b) (hgeo : IsLRegularizedGeodesicOn S T (f 0) (uIcc a b))
    {p : M} (hinitial : (fun u ↦ f u a) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ p)
    {beta : ℝ → M} (hterminal : (fun u ↦ f u b) =ᶠ[𝓝 (0 : ℝ)] beta)
    (head : ℝ) (g : SmoothRiemannianMetric I M)
    {Λ A B L V K C N Q W R : ℝ} (hb : 0 < b)
    (hΛ : 0 ≤ Λ) (hAconn : 0 ≤ A)
    (hmetric : ∀ s ∈ Icc a b, ∀ z : TangentSpace I (f 0 s),
      (S.base.metric (T - s ^ 2)).inner (f 0 s) z z ≤ Λ * g.inner (f 0 s) z z)
    (hconnection : ∀ s ∈ Icc a b, ∀ u w : TangentSpace I (f 0 s),
      Real.sqrt (g.inner (f 0 s)
        (CovariantDerivative.difference (metricCov (S.base.metric (T - s ^ 2)))
          (metricCov g) (f 0 s) u w)
        (CovariantDerivative.difference (metricCov (S.base.metric (T - s ^ 2)))
          (metricCov g) (f 0 s) u w)) ≤
        A * Real.sqrt (g.inner (f 0 s) u u) * Real.sqrt (g.inner (f 0 s) w w))
    (hvelocity : Real.sqrt (g.inner (beta 0)
      (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))) ≤ B)
    (hacceleration : Real.sqrt (g.inner (beta 0)
      (covDerivAlong g beta (fun s ↦ mfderiv 𝓘(ℝ, ℝ) I beta s (1 : ℝ)) 0)
      (covDerivAlong g beta (fun s ↦ mfderiv 𝓘(ℝ, ℝ) I beta s (1 : ℝ)) 0)) ≤ L)
    (hRm : ∀ s ∈ Icc a b,
      Real.sqrt (normSq0S (S.base.metric (T - s ^ 2)) (f 0 s) 4
        (S.base.rm04 (T - s ^ 2) (f 0 s))) ≤ K)
    (hHess : ∀ s ∈ Icc a b,
      Real.sqrt (normSq0S (S.base.metric (T - s ^ 2)) (f 0 s) 2
        (hessianSec (I := I) (S.base.connection (T - s ^ 2))
          (metricCov_smooth (I := I) (S.base.metric (T - s ^ 2)))
          (S.scalar (T - s ^ 2)) (scalarSmoothOfSolution S (T - s ^ 2)) (f 0 s))) ≤ C)
    (hRic : ∀ s ∈ Icc a b,
      Real.sqrt (normSq0S (S.base.metric (T - s ^ 2)) (f 0 s) 3
        (totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (S.base.connection (T - s ^ 2))
          (S.ricci (T - s ^ 2)) (f 0 s))) ≤ N)
    (hAvel : ∀ s ∈ Icc a b,
      Real.sqrt (g.inner (f 0 s)
        (lVelocity (I := I) (f 0) s) (lVelocity (I := I) (f 0) s)) ≤ V)
    (hY : ∀ s ∈ Icc a b,
      Real.sqrt (g.inner (f 0 s)
        (lVelocity (I := I) (fun u ↦ f u s) 0)
        (lVelocity (I := I) (fun u ↦ f u s) 0)) ≤ Q)
    (hDY : ∀ s ∈ Icc a b,
      Real.sqrt (g.inner (f 0 s)
        (covDerivAlong (I := I) g (f 0)
          (fun r ↦ lVelocity (I := I) (fun u ↦ f u r) 0) s)
        (covDerivAlong (I := I) g (f 0)
          (fun r ↦ lVelocity (I := I) (fun u ↦ f u r) 0) s)) ≤ W)
    (hs : ∀ s ∈ Icc a b, |s| ≤ R) :
    let Vh := Real.sqrt Λ * V
    let Qh := Real.sqrt Λ * Q
    let Wh := Real.sqrt Λ * (W + A * Q * V)
    deriv (fun u ↦ deriv
      (fun v ↦ (head + lRegularizedAction S T (f v) a b) / (2 * b)) u) 0 ≤
      ((b - a) * ((1 / 2 : ℝ) * (Wh ^ 2 + K * Qh ^ 2 * Vh ^ 2) +
        R ^ 2 * C * Qh ^ 2 + 3 * R * N * Vh * Qh ^ 2)) / b +
      (Real.sqrt Λ * (L + A * B ^ 2) * Vh) / (2 * b) := by
  let Vh := Real.sqrt Λ * V
  let Qh := Real.sqrt Λ * Q
  let Wh := Real.sqrt Λ * (W + A * Q * V)
  have hscale (s : ℝ) (hs : s ∈ Icc a b) (z : TangentSpace I (f 0 s)) :
      Real.sqrt ((S.base.metric (T - s ^ 2)).inner (f 0 s) z z) ≤
      Real.sqrt Λ * Real.sqrt (g.inner (f 0 s) z z) := by
    calc
      _ ≤ Real.sqrt (Λ * g.inner (f 0 s) z z) := Real.sqrt_le_sqrt (hmetric s hs z)
      _ = _ := Real.sqrt_mul hΛ _
  have hAvelActual (s : ℝ) (hs : s ∈ Icc a b) :
      Real.sqrt ((S.base.metric (T - s ^ 2)).inner (f 0 s)
        (lVelocity (I := I) (f 0) s) (lVelocity (I := I) (f 0) s)) ≤ Vh := by
    exact (hscale s hs _).trans
      (mul_le_mul_of_nonneg_left (hAvel s hs) (Real.sqrt_nonneg _))
  have hYActual (s : ℝ) (hs : s ∈ Icc a b) :
      Real.sqrt ((S.base.metric (T - s ^ 2)).inner (f 0 s)
        (lVelocity (I := I) (fun u ↦ f u s) 0)
        (lVelocity (I := I) (fun u ↦ f u s) 0)) ≤ Qh := by
    exact (hscale s hs _).trans
      (mul_le_mul_of_nonneg_left (hY s hs) (Real.sqrt_nonneg _))
  have hcentral : ContMDiff 𝓘(ℝ, ℝ) I 8 (f 0) :=
    hf.comp (contMDiff_const.prodMk contMDiff_id)
  have hDYActual (s : ℝ) (hs : s ∈ Icc a b) :
      Real.sqrt ((S.base.metric (T - s ^ 2)).inner (f 0 s)
        (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) (f 0)
          (fun r ↦ lVelocity (I := I) (fun u ↦ f u r) 0) s)
        (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) (f 0)
          (fun r ↦ lVelocity (I := I) (fun u ↦ f u r) 0) s)) ≤ Wh := by
    exact covDerivAlong_norm_le_of_connection_bound g (S.base.metric (T - s ^ 2))
      (f 0) (fun r ↦ lVelocity (I := I) (fun u ↦ f u r) 0) s
      (hcentral.mdifferentiableAt (by norm_num)) hΛ hAconn
      (hmetric s hs) (hconnection s hs) (hY s hs) (hAvel s hs) (hDY s hs)
  have hendpoint : f 0 b = beta 0 := hterminal.eq_of_nhds
  have hmetricEnd : ∀ z : TangentSpace I (beta 0),
      (S.base.metric (T - b ^ 2)).inner (beta 0) z z ≤ Λ * g.inner (beta 0) z z := by
    intro z
    rw [← hendpoint]
    exact (hmetric b ⟨hab, le_rfl⟩) z
  have hconnectionEnd : ∀ u w : TangentSpace I (beta 0),
      Real.sqrt (g.inner (beta 0)
        (CovariantDerivative.difference (metricCov (S.base.metric (T - b ^ 2)))
          (metricCov g) (beta 0) u w)
        (CovariantDerivative.difference (metricCov (S.base.metric (T - b ^ 2)))
          (metricCov g) (beta 0) u w)) ≤
        A * Real.sqrt (g.inner (beta 0) u u) * Real.sqrt (g.inner (beta 0) w w) := by
    intro u w
    rw [← hendpoint]
    exact (hconnection b ⟨hab, le_rfl⟩) u w
  exact deriv_deriv_lRegularizedAction_div_le_of_reference_norm_bounds
    S hS T f hf a b hab hgeo hinitial hterminal head g hb hΛ hAconn
    hmetricEnd hconnectionEnd hvelocity hacceleration hRm hHess hRic
    hAvelActual hYActual hDYActual hs
end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/ReferenceFieldSecondDerivative.lean ======
