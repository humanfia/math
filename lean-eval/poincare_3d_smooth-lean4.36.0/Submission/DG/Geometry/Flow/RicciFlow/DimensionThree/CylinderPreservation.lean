-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/Bochner/Scalar/Rigidity.lean, DifferentialGeometry/Geometry/Operator/Laplacian/Isometry.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/HarmonicGradient.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Cylinder.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/CylinderPreservation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.Bochner.Scalar.CoordinateFormula
import Submission.DG.Geometry.Operator.Laplacian.LeviCivitaIdentification
import Submission.DG.Geometry.Operator.Laplacian.Pullback
import Submission.DG.Geometry.Operator.Scalar.Calculus
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.Scalar.CompleteHeatComparison
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Shi.Cutoff.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.MetricComparison
import Submission.DG.Geometry.Curvature.Bochner.Scalar.TensorFormula
import Submission.DG.Geometry.Operator.Gradient.NormSquaredTime
import Submission.DG.Geometry.Metric.Family.Regularity.DifferentialOperator
import Submission.DG.Geometry.Metric.TensorInner.Estimates.CotangentNorm
import Submission.DG.Geometry.Flow.RicciFlow.Uniqueness.Forward.Isometry
import Submission.DG.Geometry.Metric.CylinderAxial
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureNullityRank
import Submission.DG.Geometry.Curvature.CurvatureOperator.CurvatureNullity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/Bochner/Scalar/Rigidity.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem covariantDerivative_gradFun_eq_zero_of_laplacian_normGradSqFun_nonpos
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (hnorm : ΔG g ⟨normGradSqFun g f, normGradSqFun_contMDiff g hf⟩ x ≤ 0)
    (hRic : 0 ≤ ricciTensor g x (gradFun g f x) (gradFun g f x))
    (hlap : 0 ≤ g.inner x (gradFun g f x) (gradFun g (ΔG g ⟨f, hf⟩) x)) :
    (LeviCivita g).toFun (fun y => gradFun g f y) x = 0 := by
  by_cases hd : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hd
    ext v
    exact @Subsingleton.elim E _ _ _
  · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    apply (frobeniusSqGradVector_eq_zero_iff g (fun y => gradFun g f y) x).mp
    have hbochner := bochner_pointwise_grad_normSq_of_boundaryless g hf x
    have hnonneg := frobeniusSq_grad_vector_nonneg g (fun y => gradFun g f y) x
    linarith

theorem covariantDerivative_gradFun_eq_zero_of_harmonic_of_locally_constant_norm
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) {c : ℝ}
    (hnorm : normGradSqFun g f =ᶠ[𝓝 x] fun _ => c)
    (hlap : ΔG g ⟨f, hf⟩ =ᶠ[𝓝 x] fun _ => 0)
    (hRic : 0 ≤ ricciTensor g x (gradFun g f x) (gradFun g f x)) :
    (LeviCivita g).toFun (fun y => gradFun g f y) x = 0 := by
  apply covariantDerivative_gradFun_eq_zero_of_laplacian_normGradSqFun_nonpos g hf x
  · have heq := Δ_g_congr_of_eventuallyEq g (normGradSqFun_contMDiff g hf)
      contMDiff_const hnorm
    exact (heq.trans (Δ_g_const g c x)).le
  · exact hRic
  · have hgrad : gradFun g (ΔG g ⟨f, hf⟩) x = 0 := by
      apply gradFun_eq_zero_of_mfderiv_eq_zero
      rw [hlap.mfderiv_eq, mfderiv_const]
      rfl
    rw [hgrad, map_zero]

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Bochner/Scalar/Rigidity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/Laplacian/Isometry.lean ======
section


noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

theorem laplacian_eq_zero_of_isometry_antisymmetry
    (g : SmoothRiemannianMetric I M) (Phi : M ≃ₘ⟮I, I⟯ M)
    (hmetric : Diffeomorph.pullbackMetricCross g Phi = g)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    {c : ℝ} (hanti : f ∘ Phi = fun y => c - f y)
    {x : M} (hfix : Phi x = x) : laplacian (LeviCivita g) g f x = 0 := by
  have h := laplacian_pullbackCross g Phi (hf (Phi x))
  rw [hmetric, hanti, hfix] at h
  rw [laplacian_sub _ _ (fun _ => mdifferentiableAt_const)
    (fun y => (hf y).mdifferentiableAt (by norm_num))
    (gradientFun_mdiffAt g contMDiff_const x)
    ((gradientFun_contMDiffAt_one g (hf x)).mdifferentiableAt (by norm_num)),
    laplacian_const] at h
  linarith only [h]

end DifferentialGeometry.Geometry.Operator
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Laplacian/Isometry.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/HarmonicGradient.lean ======
section


noncomputable section

open Bundle Set
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem differential_norm (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    normSq0S g x 1 (differential1FormFun (I := I) f x) = normGradSqFun g f x := by
  have hsharp : cotangentSharp g x (differential1FormFun (I := I) f x) = gradientFun g f x := by
    apply tangentFlatLinear_injective g x
    ext v
    change g.inner x (cotangentSharp g x (differential1FormFun (I := I) f x)) v =
      g.inner x (gradientFun g f x) v
    rw [cotangentSharp_inner, cotangentToDual_apply]
    exact differential1FormFun_apply_eq_inner_gradientFun g f x v
  rw [normSq0S_eq_inner, inner0S_one_eq_cotangent, cotangentInner_eq_sharp, hsharp]
  rfl

private theorem normGradSqFun_eq_on_slab_of_harmonic_of_ricci_nonnegative_zero
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T : ℝ} (hT : 0 < T) (hreg : Icc 0 T ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (S.base.metric 0))
    (hcurv : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 T, ∀ x,
      normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ K)
    (hRic : ∀ t ∈ Icc 0 T, BonnetMyers.RicciBoundedBelow (S.base.metric t) 0)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hharmonic : ∀ t ∈ Icc 0 T, ∀ x,
      laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) f x = 0)
    {c : ℝ} (hinitial : ∀ x, normGradSqFun (S.base.metric 0) f x = c) :
    ∀ t ∈ Icc 0 T, ∀ x, normGradSqFun (S.base.metric t) f x = c := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨K, hK, hcurv⟩ := hcurv
  have hslab : Icc 0 T ⊆ D.carrier := hreg.trans D.regular_subset
  let N : ℝ → M → ℝ := fun t => normGradSqFun (S.base.metric t) f
  let G := flowG S
  have hNcont : ContinuousOn (fun p : ℝ × M => N p.1 p.2) (Icc 0 T ×ˢ univ) :=
    hS.smoothMetric.gradient_norm_sq_continuousOn hreg hf
  have hNspace (t : ℝ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (N t) :=
    normGradSqFun_contMDiff (S.base.metric t) hf
  have hderiv (t : ℝ) (ht : t ∈ Icc 0 T) (x : M) :
      HasDerivAt (fun s => N s x)
        (2 * ricciTensor (S.base.metric t) x
          (gradFun (S.base.metric t) f x) (gradFun (S.base.metric t) f x)) t := by
    have hslots (v w : TangentSpace I x) :
        (fun a : Fin 2 => if a = 0 then v else w) = vec2 v w := by
      funext i
      fin_cases i <;> rfl
    have h := normGradSq_time (x := x) (t := t) S.base.metric (fun _ => f) (fun _ => 0)
      (S.ricci t x) ?_ ?_
    · rw [gradientFun_const, map_zero, zero_apply, mul_zero, add_zero] at h
      simp only [hslots, SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionFamily.ricciAt,
        metricRicciAt_apply_eq_ricciTensor, gradient_eq_gradFun] at h
      exact h
    · intro v w
      simpa only [hslots, SolutionOn.family_metric, SolutionOn.ricci, SolutionOn.ricciAt,
        SolutionFamily.ricci_apply] using metricDerivAt S hS ⟨t, hreg ht⟩ x v w
    · intro v
      simpa [mvfderiv] using hasDerivAt_const t (mvfderiv (I := I) f x v)
  have hpar (t : ℝ) (ht : t ∈ Icc 0 T) (x : M) :
      parabolicOperatorWithDrift G T (fun _ _ => 0) N t x ≤ 0 := by
    have hbochner := laplacian_gradient_norm_sq_eq (S.base.metric t) hf x
    have hzero : (fun y => laplacian (metricCov (S.base.metric t)) (S.base.metric t) f y) =
        fun _ => 0 := funext (hharmonic t ht)
    rw [hzero, gradientFun_const, map_zero, mul_zero, add_zero,
      metricRicciAt_apply_eq_ricciTensor] at hbochner
    simp only [gradient_eq_gradFun] at hbochner
    have hnonneg := normSq0S_nonneg (S.base.metric t) x 2
      (hessianSec (metricCov (S.base.metric t)) (metricCov_smooth (S.base.metric t)) f hf x)
    rw [parabolicOperatorWithDrift_eq, heatOperatorWithDrift_zero_drift,
      (hderiv t ht x).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hT) t ht)]
    change 2 * ricciTensor (S.base.metric t) x _ _ -
      laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (N t) x ≤ 0
    change laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (N t) x = _ at hbochner
    linarith only [hbochner, hnonneg]
  let L := (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt K
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have heq := metricEquiv_Icc S.base.metric
    (metricPDE_Icc S hS hslab (Ioo_subset_Icc_self.trans hreg))
    (fun t ht x v => ricci_quadratic_form_bound_of_solution_curvature_bound S x v (hcurv t ht x))
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) (x : M) : N t x ≤ Real.exp (2 * L * T) * c := by
    have hmetric (v : TangentSpace I x) : (S.base.metric 0).inner x v v ≤
        Real.exp (2 * L * T) * (S.base.metric t).inner x v v := by
      have h := mul_le_mul_of_nonneg_left (heq t ht x v).1 (Real.exp_pos (2 * L * t)).le
      have he : Real.exp (2 * L * t) * Real.exp (-(2 * L * (t - 0))) = 1 := by
        rw [← Real.exp_add]; simp
      rw [← mul_assoc, he, one_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
        (Geometry.Riemannian.Exponential.gInner_self_nonneg (S.base.metric t) x v))
    have hn := normSq0S_one_le_of_metric_le (S.base.metric 0) (S.base.metric t) x
      (Real.exp_pos _).le hmetric (differential1FormFun (I := I) f x)
    simpa only [differential_norm, hinitial] using hn
  have hcut := nonempty_shi_barrier_cutoff_data_of_solution S hS hT hslab
    (Ioc_subset_Icc_self.trans hreg) hcomplete hK hcurv
  have hupper : ∀ t ∈ Icc 0 T, ∀ x, N t x - c ≤ 0 := by
    apply DifferentialGeometry.Analysis.nonpositive_of_heat_subsolution_and_cutoffs G T hT
      (fun t x => N t x - c) (Real.exp (2 * L * T) * c - c)
      (hNcont.sub continuousOn_const)
      (fun t ht _ x => ((hderiv t ht x).sub_const c).differentiableAt.differentiableWithinAt)
      (fun t _ _ => (hNspace t).sub contMDiff_const)
      (fun x => by change normGradSqFun _ _ _ - c ≤ 0; rw [hinitial, sub_self])
      (fun t ht x => sub_le_sub_right (hbound t ht x) c) _ hcut
    intro t ht _ x
    rw [parabolicOperatorWithDrift_eq, heatOperatorWithDrift_zero_drift,
      ((hderiv t ht x).sub_const c).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hT) t ht)]
    change _ - laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (fun y => N t y - c) x ≤ 0
    rw [laplacian_sub_const _ _ c (fun y => (hNspace t).mdifferentiableAt (by simp))]
    have h := hpar t ht x
    rw [parabolicOperatorWithDrift_eq, heatOperatorWithDrift_zero_drift,
      (hderiv t ht x).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hT) t ht)] at h
    exact h
  intro t ht x
  apply le_antisymm (sub_nonpos.mp (hupper t ht x))
  have hm : MonotoneOn (fun s => N s x) (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    · intro s hs
      exact (hderiv s hs x).continuousAt.continuousWithinAt
    · intro s hs
      exact (hderiv s (interior_subset hs) x).hasDerivWithinAt
    · intro s hs
      have hr := hRic s (interior_subset hs) x (gradFun (S.base.metric s) f x)
      simp only [zero_mul] at hr
      exact mul_nonneg (by norm_num) hr
  simpa only [N, hinitial] using hm ⟨le_rfl, hT.le⟩ ht ht.1

theorem normGradSqFun_eq_on_slab_of_harmonic_of_ricci_nonnegative
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a ≤ b) (hreg : Icc a b ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (S.base.metric a))
    (hcurv : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ x,
      normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ K)
    (hRic : ∀ t ∈ Icc a b, BonnetMyers.RicciBoundedBelow (S.base.metric t) 0)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hharmonic : ∀ t ∈ Icc a b, ∀ x,
      laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) f x = 0)
    {c : ℝ} (hinitial : ∀ x, normGradSqFun (S.base.metric a) f x = c) :
    ∀ t ∈ Icc a b, ∀ x, normGradSqFun (S.base.metric t) f x = c := by
  rcases hab.eq_or_lt with rfl | hab
  · intro t ht x
    have ht' : t = a := le_antisymm ht.2 ht.1
    rw [ht']
    exact hinitial x
  let U := S.timeShift a
  have hU := isSolutionOn_timeShift hS a
  have hsub (t : ℝ) (ht : t ∈ Icc 0 (b - a)) : t + a ∈ Icc a b :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hregU : Icc 0 (b - a) ⊆ (D.timeShift a).regular :=
    fun t ht => hreg (hsub t ht)
  have hc : RiemannianMetricComplete (U.base.metric 0) := by
    simpa only [U, SolutionOn.timeShift_base_metric, zero_add] using hcomplete
  have hcurvU : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 (b - a), ∀ x,
      normSq0S (U.base.metric t) x 4 (U.base.rm04 t x) ≤ K := by
    obtain ⟨K, hK, hb⟩ := hcurv
    exact ⟨K, hK, fun t ht x => hb (t + a) (hsub t ht) x⟩
  have h := normGradSqFun_eq_on_slab_of_harmonic_of_ricci_nonnegative_zero U hU
    (sub_pos.mpr hab) hregU hc hcurvU (fun t ht => hRic (t + a) (hsub t ht)) hf
    (fun t ht => hharmonic (t + a) (hsub t ht))
    (by simpa only [U, SolutionOn.timeShift_base_metric, zero_add] using hinitial)
  intro t ht x
  have htx := h (t - a) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩ x
  simpa only [U, SolutionOn.timeShift_base_metric, sub_add_cancel] using htx

theorem covariantDerivative_gradFun_eq_zero_on_slab_of_harmonic_of_ricci_nonnegative
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a ≤ b) (hreg : Icc a b ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (S.base.metric a))
    (hcurv : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ x,
      normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ K)
    (hRic : ∀ t ∈ Icc a b, BonnetMyers.RicciBoundedBelow (S.base.metric t) 0)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hharmonic : ∀ t ∈ Icc a b, ∀ x,
      laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) f x = 0)
    {c : ℝ} (hinitial : ∀ x, normGradSqFun (S.base.metric a) f x = c) :
    ∀ t ∈ Icc a b, ∀ x,
      (LeviCivita (S.base.metric t)).toFun (fun y => gradFun (S.base.metric t) f y) x = 0 := by
  have hnorm := normGradSqFun_eq_on_slab_of_harmonic_of_ricci_nonnegative S hS hab hreg
    hcomplete hcurv hRic hf hharmonic hinitial
  intro t ht x
  apply covariantDerivative_gradFun_eq_zero_of_harmonic_of_locally_constant_norm
    (S.base.metric t) hf x (Filter.Eventually.of_forall (hnorm t ht))
  · apply Filter.Eventually.of_forall
    intro y
    rw [← laplacian_levi_eq]
    exact hharmonic t ht y
  · simpa only [zero_mul] using hRic t ht x (gradFun (S.base.metric t) f x)

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/HarmonicGradient.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Cylinder.lean ======
section


noncomputable section

open Bundle Set
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem laplacian_height_eq_zero_of_initial_cylinder
    {D : RealTimeInterval} (S : SolutionOn (I := I.prod 𝓘(ℝ)) (M := M × ℝ) D)
    (hS : IsSolutionOn S) {a₀ a b : ℝ} (hbuffer : a₀ < a) (hab : a < b)
    (hslab : Icc a₀ b ⊆ D.carrier) (hreg : Ioc a₀ b ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (S.base.metric a₀))
    (hcurv : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a₀ b, ∀ x,
      normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ K)
    (hRic : ∀ x (v : TangentSpace (I.prod 𝓘(ℝ)) x),
      0 ≤ ricciTensor (S.base.metric a) x v v)
    (g : SmoothRiemannianMetric I M) (hinitial : S.base.metric a = cylinderMetric g) :
    ∀ t ∈ Icc a b, ∀ x,
      laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) Prod.snd x = 0 := by
  let _ : NeZero (Module.finrank ℝ (E × ℝ)) := ⟨by
    rw [Module.finrank_prod, Module.finrank_self]; omega⟩
  intro t ht x
  let Phi := cylinderAxialDiffeomorph (I := I) (M := M) (2 * x.2) (-1) (by norm_num)
  have hinit : Diffeomorph.pullbackMetricCross (S.base.metric a) Phi = S.base.metric a := by
    rw [hinitial, Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
    exact pullback_cylinderMetric_cylinderAxialDiffeomorph g _ _ _
  have hpull := ricci_flow_pullback_eq_on_slab_of_initial_isometry S hS hbuffer hab
    hslab hreg hcomplete hcurv
    (fun y v => by simpa only [zero_mul] using hRic y v)
    Phi hinit t ht
  apply laplacian_eq_zero_of_isometry_antisymmetry (S.base.metric t) Phi hpull
    contMDiff_snd (c := 2 * x.2)
  · funext y
    simp only [Function.comp_apply, Phi, cylinderAxialDiffeomorph_apply, neg_mul, one_mul]
    rfl
  · apply Prod.ext
    · rfl
    · change 2 * x.2 + (-1) * x.2 = x.2
      ring

theorem normGradSqFun_height_eq_one_of_initial_cylinder
    {D : RealTimeInterval} (S : SolutionOn (I := I.prod 𝓘(ℝ)) (M := M × ℝ) D)
    (hS : IsSolutionOn S) {a₀ a b : ℝ} (hbuffer : a₀ < a) (hab : a < b)
    (hslab : Icc a₀ b ⊆ D.carrier) (hreg : Ioc a₀ b ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (S.base.metric a₀))
    (hcurv : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a₀ b, ∀ x,
      normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ K)
    (hRic : ∀ t ∈ Icc a b, ∀ x (v : TangentSpace (I.prod 𝓘(ℝ)) x),
      0 ≤ ricciTensor (S.base.metric t) x v v)
    (g : SmoothRiemannianMetric I M) (hinitial : S.base.metric a = cylinderMetric g) :
    ∀ t ∈ Icc a b, ∀ x, normGradSqFun (S.base.metric t) Prod.snd x = 1 := by
  let _ : NeZero (Module.finrank ℝ (E × ℝ)) := ⟨by
    rw [Module.finrank_prod, Module.finrank_self]; omega⟩
  let _ : CompleteSpace (E × ℝ) := FiniteDimensional.complete ℝ (E × ℝ)
  have hharmonic := laplacian_height_eq_zero_of_initial_cylinder S hS hbuffer hab hslab hreg hcomplete hcurv
    (hRic a ⟨le_rfl, hab.le⟩) g hinitial
  obtain ⟨K, hK, hcurv⟩ := hcurv
  have hsub : Icc a b ⊆ Icc a₀ b := fun t ht => ⟨hbuffer.le.trans ht.1, ht.2⟩
  have hcompleteA : RiemannianMetricComplete (S.base.metric a) :=
    complete_of_ricBound S hS hslab hreg
      (K := (Module.finrank ℝ (E × ℝ) : ℝ) ^ 2 * Real.sqrt K) (by positivity)
      (fun t ht x v => ricci_quadratic_form_bound_of_solution_curvature_bound S x v (hcurv t ht x))
      hcomplete ⟨hbuffer.le, hab.le⟩
  apply normGradSqFun_eq_on_slab_of_harmonic_of_ricci_nonnegative S hS hab.le
    (fun t ht => hreg ⟨hbuffer.trans_le ht.1, ht.2⟩) hcompleteA
    ⟨K, hK, fun t ht => hcurv t (hsub ht)⟩
    (fun t ht x v => by simpa only [zero_mul] using hRic t ht x v)
    contMDiff_snd hharmonic
  intro x
  rw [hinitial, normGradSqFun_def, gradFun_height_eq_cylinderAxis, cylinderMetric_axis_unit]

theorem covariantDerivative_gradFun_height_eq_zero_of_initial_cylinder
    {D : RealTimeInterval} (S : SolutionOn (I := I.prod 𝓘(ℝ)) (M := M × ℝ) D)
    (hS : IsSolutionOn S) {a₀ a b : ℝ} (hbuffer : a₀ < a) (hab : a < b)
    (hslab : Icc a₀ b ⊆ D.carrier) (hreg : Ioc a₀ b ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (S.base.metric a₀))
    (hcurv : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a₀ b, ∀ x,
      normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ K)
    (hRic : ∀ t ∈ Icc a b, ∀ x (v : TangentSpace (I.prod 𝓘(ℝ)) x),
      0 ≤ ricciTensor (S.base.metric t) x v v)
    (g : SmoothRiemannianMetric I M) (hinitial : S.base.metric a = cylinderMetric g) :
    ∀ t ∈ Icc a b, ∀ x,
      (LeviCivita (S.base.metric t)).toFun
        (fun y => gradFun (S.base.metric t) Prod.snd y) x = 0 := by
  have hharmonic := laplacian_height_eq_zero_of_initial_cylinder S hS hbuffer hab hslab hreg
    hcomplete hcurv (hRic a ⟨le_rfl, hab.le⟩) g hinitial
  have hnorm := normGradSqFun_height_eq_one_of_initial_cylinder S hS hbuffer hab hslab hreg
    hcomplete hcurv hRic g hinitial
  intro t ht x
  apply covariantDerivative_gradFun_eq_zero_of_harmonic_of_locally_constant_norm
    (S.base.metric t) contMDiff_snd x (Filter.Eventually.of_forall (hnorm t ht))
  · apply Filter.Eventually.of_forall
    intro y
    rw [← laplacian_levi_eq]
    exact hharmonic t ht y
  · exact hRic t ht x _

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/Cylinder.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/CylinderPreservation.lean ======
section


noncomputable section

open Bundle Set
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem curvatureOperatorImageAt_finrank_le_one_of_initial_cylinder
    {D : RealTimeInterval} (S : SolutionOn (I := I.prod 𝓘(ℝ)) (M := M × ℝ) D)
    (hS : IsSolutionOn S) {a₀ a b : ℝ} (hbuffer : a₀ < a) (hab : a < b)
    (hslab : Icc a₀ b ⊆ D.carrier) (hreg : Ioc a₀ b ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (S.base.metric a₀))
    (hcurv : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a₀ b, ∀ x,
      normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ K)
    (hRic : ∀ t ∈ Icc a b, ∀ x (v : TangentSpace (I.prod 𝓘(ℝ)) x),
      0 ≤ ricciTensor (S.base.metric t) x v v)
    (hdim : Module.finrank ℝ E = 2)
    (g : SmoothRiemannianMetric I M) (hinitial : S.base.metric a = cylinderMetric g) :
    ∀ t ∈ Icc a b, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.base.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.base.metric t) x)) ≤ 1 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hnorm := normGradSqFun_height_eq_one_of_initial_cylinder S hS hbuffer hab hslab hreg
    hcomplete hcurv hRic g hinitial
  have hparallel := covariantDerivative_gradFun_height_eq_zero_of_initial_cylinder S hS
    hbuffer hab hslab hreg hcomplete hcurv hRic g hinitial
  intro t ht x
  have hdim3 : Module.finrank ℝ (E × ℝ) = 3 := by
    rw [Module.finrank_prod, hdim, Module.finrank_self]
  have hnull : gradFun (S.base.metric t) Prod.snd x ∈
      curvatureOperatorImageAnnihilatorAt (S.base.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.base.metric t) x) := by
    apply (mem_curvatureOperatorImageAnnihilatorAt_iff_tensor04StandardAt_eq_zero _ _ _ _).mpr
    intro u v w
    unfold tensor04StandardAt metricAlgebraicCurvatureTensorAt
    rw [metricRm04At_inner]
    change (S.base.metric t).inner x
      (riemannOp (LeviCivita (S.base.metric t)) x u v
        (gradFun (S.base.metric t) Prod.snd x)) w = 0
    have hz := riemannOp_apply_eq_zero_of_covApply_eq_smul
      (cov := LeviCivita (S.base.metric t))
      (LeviCivita_torsion_eq_zero (S.base.metric t))
      (Z := fun y => gradFun (S.base.metric t) Prod.snd y)
      (by simpa only [gradient_eq_gradFun] using
        gradientFun_smooth (S.base.metric t) contMDiff_snd) (c := 0)
      (fun z q => by rw [hparallel t ht z]; simp) x u v
    rw [hz]
    simp
  unfold metricAlgebraicCurvatureTensorAt
  rw [DimensionThree.curvatureOperatorImageAt_finrank_eq_of_unit_curvature_nullity
    (S.base.metric t) x hdim3 (gradFun (S.base.metric t) Prod.snd x) hnull (hnorm t ht x)]
  split <;> omega

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/CylinderPreservation.lean ======
