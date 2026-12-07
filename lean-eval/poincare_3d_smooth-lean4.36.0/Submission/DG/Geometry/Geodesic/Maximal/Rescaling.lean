-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Geodesic/Reparametrization/Affine.lean, DifferentialGeometry/Geometry/Geodesic/Maximal/Uniqueness.lean, DifferentialGeometry/Geometry/Geodesic/Maximal/Rescaling.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Submission.DG.Geometry.Geodesic.Equation.Basic
import Submission.DG.Geometry.Geodesic.Maximal.Interval
import Submission.DG.Geometry.Exponential.ChartFlow.Rescaling.Basic
import Submission.DG.Geometry.Exponential.ChartFlow.Coordinates.VectorField
import Submission.DG.Analysis.Integration.Measure.Chart.Density
import Submission.DG.Geometry.Exponential.ChartFlow.Orbit.Basic
import Submission.DG.Geometry.Exponential.ChartFlow.Orbit.UniformUniqueness
import Submission.DG.Geometry.Geodesic.Equation.FromIntegralCurve

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Geodesic/Reparametrization/Affine.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

open TangentBundle
  (chartFiberCoord chartFiberCoord_def extChartAt_tangent_zero_apply_chartFiber)

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Geodesic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffelContraction_smul_left_right
    (g : SmoothRiemannianMetric I M) (α : M) (a : ℝ) (v w : E) (y : E) :
    chartChristoffelContraction (I := I) g α (a • v) (a • w) y
      = (a * a) • chartChristoffelContraction (I := I) g α v w y := by
  classical
  unfold chartChristoffelContraction
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [smul_smul]
  congr 1
  calc ∑ i, ∑ j, chartChristoffel (I := I) g α i j k y *
          chartCoord (E := E) i (a • v) * chartCoord (E := E) j (a • w)
      = ∑ i, ∑ j, chartChristoffel (I := I) g α i j k y *
          (a * chartCoord (E := E) i v) * (a * chartCoord (E := E) j w) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [chartCoord_smul, chartCoord_smul]
    _ = (a * a) * ∑ i, ∑ j, chartChristoffel (I := I) g α i j k y *
          chartCoord (E := E) i v * chartCoord (E := E) j w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        ring

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem chartFiberCoord_fiberScale
    (α : M) (c : ℝ) {q : TangentBundle I M}
    (hq : q.proj ∈ (chartAt H α).source) :
    chartFiberCoord (I := I) α
        (⟨q.proj, c • q.snd⟩ : TangentBundle I M) =
      c • chartFiberCoord (I := I) α q := by
  classical
  have hbase : q.proj ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact hq
  have hcoe : ∀ w : E,
      ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ q.proj) w =
        (trivializationAt E (TangentSpace I) α
          (⟨q.proj, w⟩ : TangentBundle I M)).2 := by
    intro w
    have hcoe' :=
      (trivializationAt E (TangentSpace I) α).coe_linearMapAt_of_mem (R := ℝ) hbase
    change ((trivializationAt E (TangentSpace I) α).linearMapAt ℝ q.proj) w = _
    exact congrFun hcoe' w
  have hL : chartFiberCoord (I := I) α
      (⟨q.proj, c • q.snd⟩ : TangentBundle I M) =
      ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ q.proj)
        (c • q.snd) := by
    rw [chartFiberCoord_def]; exact (hcoe (c • q.snd)).symm
  have hR : chartFiberCoord (I := I) α q =
      ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ q.proj)
        q.snd := by
    rw [chartFiberCoord_def]; exact (hcoe q.snd).symm
  rw [hL, hR, map_smul]

section ChartCoordBridges

omit [NeZero (Module.finrank ℝ E)] in
theorem hasDerivWithinAt_chartPhaseVF_at_zero_section_within
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : ℝ → TangentBundle I M} {S : Set ℝ} {t : ℝ}
    (ht : t ∈ S) (hsrc : (f t).proj ∈ (chartAt H α).source)
    (hf : IsMIntegralCurveOn f (geodesicVectorFieldChart (I := I) g α) S) :
    HasDerivWithinAt
      (fun s' : ℝ => extChartAt I.tangent
        (⟨α, (0 : E)⟩ : TangentBundle I M) (f s'))
      (chartPhaseVF (I := I) g α
        (extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M) (f t)))
      S t := by
  classical
  set q₀ : TangentBundle I M := (⟨α, (0 : E)⟩ : TangentBundle I M) with hq₀_def
  have hf_chsrc : f t ∈ (chartAt (ModelProd H E) q₀).source :=
    (mem_chartAt_modelProd_zero_source_iff (I := I) α (f t)).mpr hsrc
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have hchart : HasMFDerivWithinAt I.tangent 𝓘(ℝ, E × E)
      (extChartAt I.tangent q₀) Set.univ (f t)
      (tangentLinearMapOfModel (I := I.tangent) (I' := 𝓘(ℝ, E × E))
        (x := f t) (y := I.tangent (chartAt (ModelProd H E) q₀ (f t)))
        (tangentCoordChange I.tangent (f t) q₀ (f t))) := by
    have hchartRaw := (ModelWithCorners.hasMFDerivAt_model I.tangent).comp (f t)
      (((mdifferentiable_chart q₀).mdifferentiableAt hf_chsrc).hasMFDerivAt)
    refine hchartRaw.hasMFDerivWithinAt.congr_mfderiv ?_
    apply tangentLinearMapToModel_injective
    rw [tangentLinearMapToModel_comp, tangentLinearMapToModel_ofModel,
      tangentLinearMapToModel_ofModel, ContinuousLinearMap.id_comp]
    apply ContinuousLinearMap.ext
    intro v
    rw [tangentLinearMapToModel_apply,
      mfderiv_chartAt_eq_tangentCoordChange hf_chsrc]
    rfl
  have hfClean : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I.tangent f S t
      (tangentLinearMapOfModel (I := 𝓘(ℝ, ℝ)) (I' := I.tangent)
        (x := t) (y := f t)
        (ContinuousLinearMap.toSpanSingleton ℝ
          (tangentSpaceModelContinuousLinearEquiv (I := I.tangent) (f t)
            (geodesicVectorFieldChart (I := I) g α (f t))))) := by
    refine (hf t ht).congr_mfderiv ?_
    apply tangentLinearMapToModel_injective
    rw [tangentLinearMapToModel_ofModel]
    apply ContinuousLinearMap.ext_ring
    rfl
  have hcomp := HasMFDerivWithinAt.comp t hchart hfClean
    (fun _ _ => Set.mem_univ _)
  have hval :
      (tangentCoordChange I.tangent (f t) (⟨α, (0 : E)⟩ : TangentBundle I M) (f t))
          (tangentSpaceModelContinuousLinearEquiv (I := I.tangent) (f t)
            (geodesicVectorFieldChart (I := I) g α (f t))) =
        chartPhaseVF (I := I) g α
          (extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M) (f t)) := by
    trans (geodesicVectorFieldChartFiber (I := I) g α (f t))
    · exact tangentCoordChange_tangent_geodesicVF (I := I) g α (f t) hsrc
    · symm
      rw [extChartAt_tangent_zero_apply_chartFiber (I := I) α hsrc]
      rfl
  have hcompClean : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E × E)
      ((extChartAt I.tangent q₀) ∘ f) S t
      (tangentLinearMapOfModel (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E × E))
        (x := t) (y := I.tangent (chartAt (ModelProd H E) q₀ (f t)))
        (ContinuousLinearMap.toSpanSingleton ℝ
          (chartPhaseVF (I := I) g α
            (extChartAt I.tangent q₀ (f t))))) := by
    refine hcomp.congr_mfderiv ?_
    apply ContinuousLinearMap.ext
    intro r
    apply (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E × E))
      (extChartAt I.tangent q₀ (f t))).injective
    change tangentCoordChange I.tangent (f t) q₀ (f t)
        (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) t r •
          tangentSpaceModelContinuousLinearEquiv (I := I.tangent) (f t)
            (geodesicVectorFieldChart (I := I) g α (f t))) =
      tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) t r •
        chartPhaseVF (I := I) g α (extChartAt I.tangent q₀ (f t))
    rw [map_smul, hq₀_def, hval]
  exact HasMFDerivWithinAt.hasFDerivWithinAt_model hcompClean

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem hasMFDerivWithinAt_of_chartPhase_at_zero_section
    (α : M) {c : ℝ → TangentBundle I M} {S' : Set ℝ} {s₀ : ℝ} {w : E × E}
    (hcont : ContinuousWithinAt c S' s₀)
    (hsrc : (c s₀).proj ∈ (chartAt H α).source)
    (hd : HasDerivWithinAt
      (fun s => extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M) (c s)) w S' s₀) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I.tangent c S' s₀
      (tangentLinearMapOfModel (I := 𝓘(ℝ, ℝ)) (I' := I.tangent)
        (x := s₀) (y := c s₀)
        (ContinuousLinearMap.toSpanSingleton ℝ
          (tangentCoordChange I.tangent
            (⟨α, (0 : TangentSpace I α)⟩ : TangentBundle I M) (c s₀) (c s₀) w))) := by
  classical
  set q₀ : TangentBundle I M := (⟨α, (0 : E)⟩ : TangentBundle I M) with hq₀
  have hcs0_mem_extq0 : c s₀ ∈ (extChartAt I.tangent q₀).source := by
    rw [extChartAt_source]
    exact (mem_chartAt_modelProd_zero_source_iff (I := I) α (c s₀)).mpr hsrc
  have hcs0_mem_extself : c s₀ ∈ (extChartAt I.tangent (c s₀)).source :=
    mem_extChartAt_source (c s₀)
  have hUnhds : c ⁻¹' (extChartAt I.tangent q₀).source ∈ 𝓝[S'] s₀ :=
    hcont.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds' (I := I.tangent) hcs0_mem_extq0)
  refine ⟨hcont, ?_⟩
  simp only [mfld_simps]
  change HasFDerivWithinAt (fun s => extChartAt I.tangent (c s₀) (c s))
    (ContinuousLinearMap.toSpanSingleton ℝ
      (tangentCoordChange I.tangent q₀ (c s₀) (c s₀) w)) S' s₀
  have htrans : HasFDerivWithinAt
      ((extChartAt I.tangent (c s₀)) ∘ (extChartAt I.tangent q₀).symm)
      (tangentCoordChange I.tangent q₀ (c s₀) (c s₀))
      (range I.tangent)
      (extChartAt I.tangent q₀ (c s₀)) :=
    hasFDerivWithinAt_tangentCoordChange (I := I.tangent)
      (x := q₀) (y := c s₀) (z := c s₀)
      ⟨hcs0_mem_extq0, hcs0_mem_extself⟩
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt] at hd
  have hmaps : MapsTo (fun s => extChartAt I.tangent q₀ (c s))
      (S' ∩ c ⁻¹' (extChartAt I.tangent q₀).source) (range I.tangent) := by
    intro s hs
    exact extChartAt_target_subset_range q₀ ((extChartAt I.tangent q₀).map_source hs.2)
  have hcomp : HasFDerivWithinAt
      (((extChartAt I.tangent (c s₀)) ∘ (extChartAt I.tangent q₀).symm) ∘
        (fun s => extChartAt I.tangent q₀ (c s)))
      ((tangentCoordChange I.tangent q₀ (c s₀) (c s₀)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ w))
      (S' ∩ c ⁻¹' (extChartAt I.tangent q₀).source) s₀ :=
    HasFDerivWithinAt.comp s₀ htrans (hd.mono Set.inter_subset_left) hmaps
  have hfun_congr : Set.EqOn
      (((extChartAt I.tangent (c s₀)) ∘ (extChartAt I.tangent q₀).symm) ∘
        (fun s => extChartAt I.tangent q₀ (c s)))
      (fun s => extChartAt I.tangent (c s₀) (c s))
      (S' ∩ c ⁻¹' (extChartAt I.tangent q₀).source) := by
    intro s hs
    simp only [Function.comp_apply]
    rw [(extChartAt I.tangent q₀).left_inv hs.2]
  have hself : (fun s => extChartAt I.tangent (c s₀) (c s)) s₀ =
      (((extChartAt I.tangent (c s₀)) ∘ (extChartAt I.tangent q₀).symm) ∘
        (fun s => extChartAt I.tangent q₀ (c s))) s₀ := by
    simp only [Function.comp_apply]
    rw [(extChartAt I.tangent q₀).left_inv hcs0_mem_extq0]
  have hCLM_eq : (tangentCoordChange I.tangent q₀ (c s₀) (c s₀)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ w)
      = ContinuousLinearMap.toSpanSingleton ℝ
          (tangentCoordChange I.tangent q₀ (c s₀) (c s₀) w) := by
    apply ContinuousLinearMap.ext
    intro r
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.toSpanSingleton_apply, map_smul]
  rw [hCLM_eq] at hcomp
  have hcomp2 : HasFDerivWithinAt (fun s => extChartAt I.tangent (c s₀) (c s))
      (ContinuousLinearMap.toSpanSingleton ℝ
        (tangentCoordChange I.tangent q₀ (c s₀) (c s₀) w))
      (S' ∩ c ⁻¹' (extChartAt I.tangent q₀).source) s₀ :=
    hcomp.congr hfun_congr.symm hself
  rwa [hasFDerivWithinAt_inter' hUnhds] at hcomp2

end ChartCoordBridges

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem hasMFDerivWithinAt_of_chartDeriv_self
    {c : ℝ → TangentBundle I M} {S' : Set ℝ} {s₀ : ℝ} {w : E × E}
    (hcont : ContinuousWithinAt c S' s₀)
    (hd : HasDerivWithinAt (fun s => extChartAt I.tangent (c s₀) (c s)) w S' s₀) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I.tangent c S' s₀
      (tangentLinearMapOfModel (I := 𝓘(ℝ, ℝ)) (I' := I.tangent)
        (x := s₀) (y := c s₀)
        (ContinuousLinearMap.toSpanSingleton ℝ
          (tangentCoordChange I.tangent (c s₀) (c s₀) (c s₀) w))) := by
  refine ⟨hcont, ?_⟩
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt] at hd
  simp only [mfld_simps]
  change HasFDerivWithinAt (fun s => extChartAt I.tangent (c s₀) (c s))
    (ContinuousLinearMap.toSpanSingleton ℝ
      (tangentCoordChange I.tangent (c s₀) (c s₀) (c s₀) w)) S' s₀
  rw [tangentCoordChange_self (I := I.tangent) (mem_extChartAt_source (c s₀))]
  exact hd

omit [NeZero (Module.finrank ℝ E)] in
theorem geodesicVectorFieldChart_eq_zero_of_notMem_source
    (g : SmoothRiemannianMetric I M) (α : M) (p : TangentBundle I M)
    (hp : p.proj ∉ (chartAt H α).source) :
    geodesicVectorFieldChart (I := I) g α p = 0 := by
  unfold geodesicVectorFieldChart
  have hbase : p ∉ (trivializationAt (E × E) (TangentSpace I.tangent)
      (⟨α, (0 : E)⟩ : TangentBundle I M)).baseSet := by
    rw [← geodesicChartDomain_eq_trivBaseSet]
    exact fun hh => hp (proj_mem_chartAt_source_of_mem_geodesicChartDomain (I := I) hh)
  rw [Bundle.Trivialization.symmL_apply_of_notMem _ hbase]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem extChartAt_tangent_zero_fiberScale (β : M) (c : ℝ) {q : TangentBundle I M}
    (hq : q.proj ∈ (chartAt H β).source) :
    extChartAt I.tangent (⟨β, (0 : E)⟩ : TangentBundle I M)
        (⟨q.proj, c • q.snd⟩ : TangentBundle I M)
      = rescaleChartOrbit (E := E) c
        (extChartAt I.tangent (⟨β, (0 : E)⟩ : TangentBundle I M) q) := by
  rw [extChartAt_tangent_zero_apply_chartFiber (I := I) β hq,
      extChartAt_tangent_zero_apply_chartFiber (I := I) β
        (show (⟨q.proj, c • q.snd⟩ : TangentBundle I M).proj ∈ (chartAt H β).source from hq),
      rescaleChartOrbit_apply]
  exact Prod.ext rfl (chartFiberCoord_fiberScale (I := I) β c hq)

omit [NeZero (Module.finrank ℝ E)] in
theorem tangentCoordChange_zero_section_geodesicVF
    (g : SmoothRiemannianMetric I M) (α : M) (q : TangentBundle I M)
    (hq : q.proj ∈ (chartAt H α).source) :
    tangentCoordChange I.tangent
        (⟨α, (0 : TangentSpace I α)⟩ : TangentBundle I M) q q
      (geodesicVectorFieldChartFiber (I := I) g α q)
      = tangentSpaceModelContinuousLinearEquiv (I := I.tangent) q
          (geodesicVectorFieldChart (I := I) g α q) := by
  classical
  have hfwd := tangentCoordChange_tangent_geodesicVF (I := I) g α q hq
  rw [← hfwd]
  rw [tangentCoordChange_comp (I := I.tangent)
    (w := q) (x := (⟨α, (0 : TangentSpace I α)⟩ : TangentBundle I M))
    (y := q) (z := q)]
  · rw [tangentCoordChange_self (I := I.tangent) (mem_extChartAt_source q)]
  · have hself : q ∈ (extChartAt I.tangent q).source := mem_extChartAt_source q
    have hα : q ∈ (extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M)).source := by
      rw [extChartAt_source]
      exact (mem_chartAt_modelProd_zero_source_iff (I := I) α q).mpr hq
    exact ⟨⟨hself, hα⟩, hself⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPhaseVF_extChartAt_zero_section
    (g : SmoothRiemannianMetric I M) (α : M)
    {p : TangentBundle I M} (hp : p.proj ∈ (chartAt H α).source) :
    chartPhaseVF (I := I) g α
        (extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M) p)
      = geodesicVectorFieldChartFiber (I := I) g α p := by
  rw [extChartAt_tangent_zero_apply_chartFiber (I := I) α hp]
  rfl

private theorem hasDerivAt_affine (c d s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => c * s + d) c s₀ := by
  have h1 : HasDerivAt (fun s : ℝ => c * s + d) (c * 1) s₀ :=
    ((hasDerivAt_id s₀).const_mul c).add_const d
  simpa using h1

private noncomputable def fiberRescaleCLM (c : ℝ) : (E × E) →L[ℝ] (E × E) :=
  (ContinuousLinearMap.id ℝ E).prodMap (c • (ContinuousLinearMap.id ℝ E))

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
private theorem fiberRescaleCLM_apply (c : ℝ) (y : E × E) :
    fiberRescaleCLM (E := E) c y = (y.1, c • y.2) := by
  change ((ContinuousLinearMap.id ℝ E) y.1, (c • (ContinuousLinearMap.id ℝ E)) y.2) = _
  refine Prod.ext rfl ?_
  change (c • (ContinuousLinearMap.id ℝ E)) y.2 = c • y.2
  rw [smul_apply]; rfl

omit [NeZero (Module.finrank ℝ E)] in
private theorem inchart_rescaledLift_chartPhase
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : ℝ → TangentBundle I M} {S : Set ℝ}
    (hf : IsMIntegralCurveOn f (geodesicVectorFieldChart (I := I) g α) S) (c d : ℝ)
    {s₀ : ℝ} (hs₀ : c * s₀ + d ∈ S)
    (hsrc : (f (c * s₀ + d)).proj ∈ (chartAt H α).source) :
    HasDerivWithinAt
      (fun s : ℝ => extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M)
        (⟨(f (c * s + d)).proj, c • (f (c * s + d)).snd⟩ : TangentBundle I M))
      (chartPhaseVF (I := I) g α
        (extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M)
          (⟨(f (c * s₀ + d)).proj, c • (f (c * s₀ + d)).snd⟩ : TangentBundle I M)))
      {s : ℝ | c * s + d ∈ S} s₀ := by
  classical
  set a : ℝ := c * s₀ + d with ha_def
  set aff : ℝ → ℝ := fun s => c * s + d with haff_def
  have haff_deriv : HasDerivWithinAt aff c {s : ℝ | c * s + d ∈ S} s₀ :=
    (hasDerivAt_affine c d s₀).hasDerivWithinAt
  have hmaps : MapsTo aff {s : ℝ | c * s + d ∈ S} S := fun s hs => hs
  have haff_s0 : aff s₀ = a := rfl
  have hfwd : HasDerivWithinAt
      (fun s' : ℝ => extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M) (f s'))
      (chartPhaseVF (I := I) g α
        (extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M) (f a))) S a :=
    hasDerivWithinAt_chartPhaseVF_at_zero_section_within (I := I) g α hs₀ hsrc hf
  have hcomp : HasDerivWithinAt
      ((fun s' : ℝ => extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M) (f s')) ∘ aff)
      (c • chartPhaseVF (I := I) g α
        (extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M) (f a)))
      {s : ℝ | c * s + d ∈ S} s₀ :=
    HasDerivWithinAt.scomp (x := s₀) (haff_s0 ▸ hfwd) haff_deriv hmaps
  have hcomp2 : HasDerivWithinAt
      (fun s => fiberRescaleCLM (E := E) c
        ((fun s' : ℝ => extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M) (f s')) (aff s)))
      (fiberRescaleCLM (E := E) c (c • chartPhaseVF (I := I) g α
        (extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M) (f a))))
      {s : ℝ | c * s + d ∈ S} s₀ :=
    (fiberRescaleCLM (E := E) c).hasFDerivAt.comp_hasDerivWithinAt s₀ hcomp
  have hderiv_eq :
      fiberRescaleCLM (E := E) c (c • chartPhaseVF (I := I) g α
        (extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M) (f a)))
      = chartPhaseVF (I := I) g α
        (extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M)
          (⟨(f a).proj, c • (f a).snd⟩ : TangentBundle I M)) := by
    rw [extChartAt_tangent_zero_fiberScale (I := I) α c hsrc]
    set z : E × E := extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M) (f a) with hz
    rw [fiberRescaleCLM_apply, rescaleChartOrbit_apply]
    have hpvf : chartPhaseVF (I := I) g α z =
        (z.2, -chartChristoffelContraction (I := I) g α z.2 z.2 z.1) := rfl
    have hrhs : chartPhaseVF (I := I) g α (z.1, c • z.2) =
        (c • z.2, -(c * c) • chartChristoffelContraction (I := I) g α z.2 z.2 z.1) := by
      have h0 : chartPhaseVF (I := I) g α (z.1, c • z.2) =
          (c • z.2, -chartChristoffelContraction (I := I) g α (c • z.2) (c • z.2) z.1) := rfl
      rw [h0]
      refine Prod.ext rfl ?_
      have hΓ : chartChristoffelContraction (I := I) g α (c • z.2) (c • z.2) z.1 =
          (c * c) • chartChristoffelContraction (I := I) g α z.2 z.2 z.1 :=
        chartChristoffelContraction_smul_left_right (I := I) g α c z.2 z.2 z.1
      change -chartChristoffelContraction (I := I) g α (c • z.2) (c • z.2) z.1 =
          -(c * c) • chartChristoffelContraction (I := I) g α z.2 z.2 z.1
      rw [hΓ, neg_smul]
    rw [hrhs, hpvf]
    simp only [Prod.smul_mk, smul_neg, smul_smul]
    refine Prod.ext rfl ?_
    rw [neg_smul]
  rw [hderiv_eq] at hcomp2
  have hf_cont : ContinuousWithinAt (fun s => f (aff s)) {s : ℝ | c * s + d ∈ S} s₀ :=
    ((haff_s0 ▸ hf.continuousWithinAt hs₀ :
      ContinuousWithinAt f S (aff s₀))).comp haff_deriv.continuousWithinAt hmaps
  have hproj_cont : ContinuousWithinAt (fun s => (f (aff s)).proj)
      {s : ℝ | c * s + d ∈ S} s₀ :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousWithinAt.comp hf_cont
      (mapsTo_univ _ _)
  have hUnhds : (fun s => (f (aff s)).proj) ⁻¹' (chartAt H α).source ∈
      𝓝[{s : ℝ | c * s + d ∈ S}] s₀ := by
    apply hproj_cont.preimage_mem_nhdsWithin
    refine (chartAt H α).open_source.mem_nhds ?_
    show (f (aff s₀)).proj ∈ (chartAt H α).source
    rw [haff_s0]; exact hsrc
  refine HasDerivWithinAt.congr_of_eventuallyEq hcomp2 ?_ ?_
  · filter_upwards [hUnhds] with s hs
    have hssrc : (f (aff s)).proj ∈ (chartAt H α).source := hs
    change extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M)
          (⟨(f (c * s + d)).proj, c • (f (c * s + d)).snd⟩ : TangentBundle I M)
      = fiberRescaleCLM (E := E) c
          (extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M) (f (aff s)))
    rw [extChartAt_tangent_zero_fiberScale (I := I) α c hssrc, fiberRescaleCLM_apply,
      rescaleChartOrbit_apply]
  · show extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M)
          (⟨(f (c * s₀ + d)).proj, c • (f (c * s₀ + d)).snd⟩ : TangentBundle I M)
      = fiberRescaleCLM (E := E) c
          ((fun s' : ℝ => extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M) (f s')) (aff s₀))
    have hssrc : (f (aff s₀)).proj ∈ (chartAt H α).source := by rw [haff_s0]; exact hsrc
    change extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M)
          (⟨(f (c * s₀ + d)).proj, c • (f (c * s₀ + d)).snd⟩ : TangentBundle I M)
      = fiberRescaleCLM (E := E) c
          (extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M) (f (aff s₀)))
    rw [extChartAt_tangent_zero_fiberScale (I := I) α c hssrc, fiberRescaleCLM_apply,
      rescaleChartOrbit_apply]

omit [NeZero (Module.finrank ℝ E)] in
private theorem offchart_rescaledLift_chartDeriv_self
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : ℝ → TangentBundle I M} {S : Set ℝ}
    (hf : IsMIntegralCurveOn f (geodesicVectorFieldChart (I := I) g α) S) (c d : ℝ)
    {s₀ : ℝ} (hs₀ : c * s₀ + d ∈ S)
    (hoff : (f (c * s₀ + d)).proj ∉ (chartAt H α).source) :
    HasDerivWithinAt
      (fun s : ℝ => extChartAt I.tangent
        (⟨(f (c * s₀ + d)).proj, c • (f (c * s₀ + d)).snd⟩ : TangentBundle I M)
        (⟨(f (c * s + d)).proj, c • (f (c * s + d)).snd⟩ : TangentBundle I M))
      0 {s : ℝ | c * s + d ∈ S} s₀ := by
  classical
  set a : ℝ := c * s₀ + d with ha_def
  set aff : ℝ → ℝ := fun s => c * s + d with haff_def
  set β : M := (f a).proj with hβ
  have haff_deriv : HasDerivWithinAt aff c {s : ℝ | c * s + d ∈ S} s₀ :=
    (hasDerivAt_affine c d s₀).hasDerivWithinAt
  have hmaps : MapsTo aff {s : ℝ | c * s + d ∈ S} S := fun s hs => hs
  have haff_s0 : aff s₀ = a := rfl
  have hself_source : f a ∈ (extChartAt I.tangent (f a)).source := mem_extChartAt_source (f a)
  have hfwd : HasDerivWithinAt (fun s' => extChartAt I.tangent (f a) (f s'))
      (tangentCoordChange I.tangent (f a) (f a) (f a)
        (tangentSpaceModelContinuousLinearEquiv (I := I.tangent) (f a)
          (geodesicVectorFieldChart (I := I) g α (f a)))) S a :=
    hf.hasDerivWithinAt (t₀ := a) hs₀ hself_source
  have hVzero : geodesicVectorFieldChart (I := I) g α (f a) = 0 :=
    geodesicVectorFieldChart_eq_zero_of_notMem_source (I := I) g α (f a) hoff
  have hVzero_model :
      tangentSpaceModelContinuousLinearEquiv (I := I.tangent) (f a)
          (geodesicVectorFieldChart (I := I) g α (f a)) = 0 := by
    rw [hVzero, map_zero]
  have hfwd0 : HasDerivWithinAt (fun s' => extChartAt I.tangent (f a) (f s'))
      (0 : E × E) S a := hfwd.congr_deriv (by rw [hVzero_model, map_zero])
  have hcomp : HasDerivWithinAt
      ((fun s' => extChartAt I.tangent (f a) (f s')) ∘ aff) (c • (0 : E × E))
      {s : ℝ | c * s + d ∈ S} s₀ :=
    HasDerivWithinAt.scomp (x := s₀) (haff_s0 ▸ hfwd0) haff_deriv hmaps
  rw [smul_zero] at hcomp
  have hcomp2 : HasDerivWithinAt
      (fun s => fiberRescaleCLM (E := E) c ((fun s' => extChartAt I.tangent (f a) (f s')) (aff s)))
      (fiberRescaleCLM (E := E) c (0 : E × E)) {s : ℝ | c * s + d ∈ S} s₀ :=
    (fiberRescaleCLM (E := E) c).hasFDerivAt.comp_hasDerivWithinAt s₀ hcomp
  rw [map_zero] at hcomp2
  have hf_cont : ContinuousWithinAt (fun s => f (aff s)) {s : ℝ | c * s + d ∈ S} s₀ :=
    ((haff_s0 ▸ hf.continuousWithinAt hs₀ :
      ContinuousWithinAt f S (aff s₀))).comp haff_deriv.continuousWithinAt hmaps
  have hproj_cont : ContinuousWithinAt (fun s => (f (aff s)).proj)
      {s : ℝ | c * s + d ∈ S} s₀ :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousWithinAt.comp hf_cont
      (mapsTo_univ _ _)
  have hβsource : β ∈ (chartAt H β).source := mem_chart_source H β
  have hpe : extChartAt I.tangent (⟨β, (0 : E)⟩ : TangentBundle I M)
      = extChartAt I.tangent (f a) := by
    rw [hβ, FiberBundle.extChartAt, FiberBundle.extChartAt]
  have hUnhds : (fun s => (f (aff s)).proj) ⁻¹' (chartAt H β).source ∈
      𝓝[{s : ℝ | c * s + d ∈ S}] s₀ := by
    apply hproj_cont.preimage_mem_nhdsWithin
    refine (chartAt H β).open_source.mem_nhds ?_
    show (f (aff s₀)).proj ∈ (chartAt H β).source
    rw [haff_s0]; exact hβsource
  refine HasDerivWithinAt.congr_of_eventuallyEq hcomp2 ?_ ?_
  · filter_upwards [hUnhds] with s hs
    have hssrc : (f (aff s)).proj ∈ (chartAt H β).source := hs
    change extChartAt I.tangent (⟨β, (0 : E)⟩ : TangentBundle I M)
          (⟨(f (c * s + d)).proj, c • (f (c * s + d)).snd⟩ : TangentBundle I M)
      = fiberRescaleCLM (E := E) c (extChartAt I.tangent (f a) (f (aff s)))
    rw [← hpe, extChartAt_tangent_zero_fiberScale (I := I) β c hssrc, fiberRescaleCLM_apply,
      rescaleChartOrbit_apply]
  · have hssrc : (f (aff s₀)).proj ∈ (chartAt H β).source := by rw [haff_s0]; exact hβsource
    change extChartAt I.tangent (⟨β, (0 : E)⟩ : TangentBundle I M)
          (⟨(f (c * s₀ + d)).proj, c • (f (c * s₀ + d)).snd⟩ : TangentBundle I M)
      = fiberRescaleCLM (E := E) c (extChartAt I.tangent (f a) (f (aff s₀)))
    rw [← hpe, extChartAt_tangent_zero_fiberScale (I := I) β c hssrc, fiberRescaleCLM_apply,
      rescaleChartOrbit_apply]

omit [NeZero (Module.finrank ℝ E)] in
private theorem rescaledLift_continuousWithinAt
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : ℝ → TangentBundle I M} {S : Set ℝ}
    (hf : IsMIntegralCurveOn f (geodesicVectorFieldChart (I := I) g α) S) (c d : ℝ)
    {s₀ : ℝ} (hs₀ : c * s₀ + d ∈ S) :
    ContinuousWithinAt
      (fun s => (⟨(f (c * s + d)).proj, c • (f (c * s + d)).snd⟩ : TangentBundle I M))
      {s : ℝ | c * s + d ∈ S} s₀ := by
  classical
  set aff : ℝ → ℝ := fun s => c * s + d with haff
  set L : ℝ → TangentBundle I M :=
    fun s => (⟨(f (aff s)).proj, c • (f (aff s)).snd⟩ : TangentBundle I M) with hL
  have haff_cont : ContinuousWithinAt aff {s : ℝ | c * s + d ∈ S} s₀ :=
    (hasDerivAt_affine c d s₀).continuousAt.continuousWithinAt
  have hmaps : MapsTo aff {s : ℝ | c * s + d ∈ S} S := fun s hs => hs
  have hf_cont_a : ContinuousWithinAt f S (aff s₀) := hf.continuousWithinAt hs₀
  have hfaff_cont : ContinuousWithinAt (fun s => f (aff s)) {s : ℝ | c * s + d ∈ S} s₀ :=
    hf_cont_a.comp haff_cont hmaps
  rw [FiberBundle.continuousWithinAt_totalSpace] at hfaff_cont ⊢
  obtain ⟨hproj, hfib⟩ := hfaff_cont
  refine ⟨hproj, ?_⟩
  have hUnhds : (fun s => (f (aff s)).proj) ⁻¹' (chartAt H (L s₀).proj).source ∈
      𝓝[{s : ℝ | c * s + d ∈ S}] s₀ := by
    apply hproj.preimage_mem_nhdsWithin
    exact (chartAt H (L s₀).proj).open_source.mem_nhds (mem_chart_source H (L s₀).proj)
  have hcong : (fun s => ((trivializationAt E (TangentSpace I) (L s₀).proj) (L s)).2)
      =ᶠ[𝓝[{s : ℝ | c * s + d ∈ S}] s₀]
      (fun s => c • ((trivializationAt E (TangentSpace I) (L s₀).proj) (f (aff s))).2) := by
    filter_upwards [hUnhds] with s hs
    exact chartFiberCoord_fiberScale (I := I) (L s₀).proj c (q := f (aff s)) hs
  refine ContinuousWithinAt.congr_of_eventuallyEq (hfib.const_smul c) hcong ?_
  exact chartFiberCoord_fiberScale (I := I) (L s₀).proj c (q := f (aff s₀))
    (mem_chart_source H (L s₀).proj)

omit [NeZero (Module.finrank ℝ E)] in
theorem scaledTangentLift_transport
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : ℝ → TangentBundle I M} {S : Set ℝ}
    (hf : IsMIntegralCurveOn f (geodesicVectorFieldChart (I := I) g α) S)
    (c d : ℝ) :
    IsMIntegralCurveOn
      (fun s : ℝ =>
        (⟨(f (c * s + d)).proj, c • (f (c * s + d)).snd⟩ : TangentBundle I M))
      (geodesicVectorFieldChart (I := I) g α)
      {s : ℝ | c * s + d ∈ S} := by
  classical
  set L : ℝ → TangentBundle I M :=
    fun s => (⟨(f (c * s + d)).proj, c • (f (c * s + d)).snd⟩ : TangentBundle I M) with hL
  intro s₀ hs₀
  have hs₀' : c * s₀ + d ∈ S := hs₀
  have hLcont : ContinuousWithinAt L {s : ℝ | c * s + d ∈ S} s₀ :=
    rescaledLift_continuousWithinAt (I := I) g α hf c d hs₀'
  by_cases hsrc : (f (c * s₀ + d)).proj ∈ (chartAt H α).source
  · have hdin := inchart_rescaledLift_chartPhase (I := I) g α hf c d hs₀' hsrc
    have hLsrc : (L s₀).proj ∈ (chartAt H α).source := hsrc
    have hrev := hasMFDerivWithinAt_of_chartPhase_at_zero_section (I := I) α (c := L) (s₀ := s₀)
      (w := chartPhaseVF (I := I) g α
        (extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M) (L s₀)))
      hLcont hLsrc hdin
    have heq : geodesicVectorFieldChart (I := I) g α (L s₀)
        = (tangentSpaceModelContinuousLinearEquiv (I := I.tangent) (L s₀)).symm
            (tangentCoordChange I.tangent
              (⟨α, (0 : TangentSpace I α)⟩ : TangentBundle I M) (L s₀) (L s₀)
              (chartPhaseVF (I := I) g α
                (extChartAt I.tangent
                  (⟨α, (0 : TangentSpace I α)⟩ : TangentBundle I M) (L s₀)))) := by
      apply (tangentSpaceModelContinuousLinearEquiv (I := I.tangent) (L s₀)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      have hphase : chartPhaseVF (I := I) g α
          (extChartAt I.tangent
            (⟨α, (0 : TangentSpace I α)⟩ : TangentBundle I M) (L s₀)) =
          geodesicVectorFieldChartFiber (I := I) g α (L s₀) :=
        chartPhaseVF_extChartAt_zero_section (I := I) g α hLsrc
      rw [hphase]
      exact (tangentCoordChange_zero_section_geodesicVF
        (I := I) g α (L s₀) hLsrc).symm
    rw [heq]
    exact hrev
  · have hdoff := offchart_rescaledLift_chartDeriv_self (I := I) g α hf c d hs₀' hsrc
    have hrev := hasMFDerivWithinAt_of_chartDeriv_self (I := I) (c := L) (s₀ := s₀) (w := 0)
      hLcont hdoff
    have hVzero : geodesicVectorFieldChart (I := I) g α (L s₀) = 0 :=
      geodesicVectorFieldChart_eq_zero_of_notMem_source (I := I) g α (L s₀) hsrc
    have heq : geodesicVectorFieldChart (I := I) g α (L s₀)
        = (tangentSpaceModelContinuousLinearEquiv (I := I.tangent) (L s₀)).symm
            (tangentCoordChange I.tangent (L s₀) (L s₀) (L s₀) (0 : E × E)) := by
      rw [tangentCoordChange_self (I := I.tangent) (mem_extChartAt_source (L s₀)) (v := 0),
        map_zero]
      exact hVzero
    rw [heq]
    exact hrev

omit [NeZero (Module.finrank ℝ E)] in
open Filter in
theorem isMIntegralCurveOn_geodesicVectorField_comp_affine [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → TangentBundle I M} {S : Set ℝ}
    (hf : IsMIntegralCurveOn f (geodesicVectorField (I := I) g) S)
    (c d : ℝ) :
    IsMIntegralCurveOn
      (fun s : ℝ =>
        (⟨(f (c * s + d)).proj, c • (f (c * s + d)).snd⟩ : TangentBundle I M))
      (geodesicVectorField (I := I) g) {s : ℝ | c * s + d ∈ S} := by
  classical
  intro s₀ hs₀
  let u₀ : ℝ := c * s₀ + d
  let α : M := (f u₀).proj
  let T : Set ℝ := S ∩ (fun t => (f t).proj) ⁻¹' (chartAt H α).source
  have hu₀S : u₀ ∈ S := hs₀
  have hu₀src : (f u₀).proj ∈ (chartAt H α).source := by
    simp only [α]
    exact mem_chart_source H (f u₀).proj
  have hproj_cont : ContinuousWithinAt (fun t => (f t).proj) S u₀ :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp_continuousWithinAt
      (hf.continuousWithinAt hu₀S)
  have hsrc_nhds : (fun t => (f t).proj) ⁻¹' (chartAt H α).source ∈ 𝓝[S] u₀ :=
    hproj_cont.preimage_mem_nhdsWithin
      ((chartAt H α).open_source.mem_nhds hu₀src)
  have hT_nhds : T ∈ 𝓝[S] u₀ := by
    dsimp only [T]
    exact inter_mem self_mem_nhdsWithin hsrc_nhds
  have hTsrc : ∀ t ∈ T, (f t).proj ∈ (chartAt H α).source :=
    fun _ ht => ht.2
  have hf_chart :
      IsMIntegralCurveOn f (geodesicVectorFieldChart (I := I) g α) T := by
    apply (isMIntegralCurveOn_geodesicVectorFieldChart_iff (I := I) g α hTsrc).mpr
    exact hf.mono inter_subset_left
  have hscaled := scaledTangentLift_transport (I := I) g α hf_chart c d
  have hs₀T : c * s₀ + d ∈ T := by
    rw [show c * s₀ + d = u₀ from rfl]
    exact ⟨hu₀S, hu₀src⟩
  have hderiv := hscaled s₀ hs₀T
  have haff_cont : Continuous (fun s : ℝ => c * s + d) :=
    (continuous_const.mul continuous_id).add continuous_const
  have hpreT : {s : ℝ | c * s + d ∈ T} ∈ 𝓝[{s : ℝ | c * s + d ∈ S}] s₀ := by
    change (fun s : ℝ => c * s + d) ⁻¹' T ∈
      𝓝[(fun s : ℝ => c * s + d) ⁻¹' S] s₀
    exact haff_cont.continuousAt.continuousWithinAt.preimage_mem_nhdsWithin'' hT_nhds rfl
  have hderiv' := hderiv.mono_of_mem_nhdsWithin hpreT
  have hLsrc :
      ((⟨(f (c * s₀ + d)).proj, c • (f (c * s₀ + d)).snd⟩ :
        TangentBundle I M)).proj ∈ (chartAt H α).source := by
    change (f u₀).proj ∈ (chartAt H α).source
    exact hu₀src
  simpa only [geodesicVectorFieldChart_eq_geodesicVectorField
    (I := I) g α hLsrc] using hderiv'

section AffinePathELengthReparam


variable [Bundle.RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)] in
theorem pathELength_comp_affineHomeo
    (γ : ℝ → M) {a b : ℝ} (c d : ℝ) (hab : a ≤ b) (hc : 0 < c)
    (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Set.Icc a b)) :
    pathELength I (fun s : ℝ => γ (c * s + d)) ((a - d) / c) ((b - d) / c)
      = pathELength I γ a b := by
  set f : ℝ → ℝ := fun s : ℝ => c * s + d with hf_def
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hfa : f ((a - d) / c) = a := by
    simp only [hf_def]
    rw [mul_div_cancel₀ _ hc_ne]
    ring
  have hfb : f ((b - d) / c) = b := by
    simp only [hf_def]
    rw [mul_div_cancel₀ _ hc_ne]
    ring
  have hab' : (a - d) / c ≤ (b - d) / c := by
    rw [div_le_div_iff_of_pos_right hc]
    linarith
  have hf_mono : MonotoneOn f (Set.Icc ((a - d) / c) ((b - d) / c)) := by
    intro x _ y _ hxy
    simp only [hf_def]
    have : c * x ≤ c * y := mul_le_mul_of_nonneg_left hxy hc.le
    linarith
  have hf_diff : DifferentiableOn ℝ f (Set.Icc ((a - d) / c) ((b - d) / c)) := by
    intro x _
    have hdiff : Differentiable ℝ f := by
      simp only [hf_def]
      exact ((differentiable_const c).mul differentiable_id).add (differentiable_const d)
    exact (hdiff x).differentiableWithinAt
  have hγ' : MDifferentiableOn 𝓘(ℝ, ℝ) I γ
      (Set.Icc (f ((a - d) / c)) (f ((b - d) / c))) := by
    rw [hfa, hfb]; exact hγ
  have hmain :
      pathELength I (γ ∘ f) ((a - d) / c) ((b - d) / c)
        = pathELength I γ (f ((a - d) / c)) (f ((b - d) / c)) :=
    pathELength_comp_of_monotoneOn (I := I) (γ := γ) hab' hf_mono hf_diff hγ'
  rw [hfa, hfb] at hmain
  exact hmain

end AffinePathELengthReparam

end Geodesic
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Geodesic/Reparametrization/Affine.lean ======

-- ====== begin DifferentialGeometry/Geometry/Geodesic/Maximal/Uniqueness.lean ======
section


noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [I.Boundaryless] [T2Space (TangentBundle I M)]

theorem maximalGeodesic_eqOn
    (g : SmoothRiemannianMetric I M)
    {p : M} {v : TangentSpace I p}
    {γ : ℝ → M} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conn : IsPreconnected J)
    (h0J : (0 : ℝ) ∈ J)
    (hγ : IsGeodesicOnWithInitial (I := I) g γ J p v) :
    Set.EqOn (maximalGeodesic (I := I) g p v) γ J := by
  classical
  intro t ht
  have ht_mem : t ∈ maximalGeodesicInterval (I := I) g p v :=
    ⟨γ, J, hJ_open, hJ_conn, h0J, ht, hγ⟩
  rw [maximalGeodesic_of_mem (I := I) ht_mem]
  obtain ⟨J', hJ'_open, hJ'_conn, h0J', htJ', hγ'⟩ :=
    maximalGeodesicChosenCurve_spec (I := I) g p v ht_mem
  obtain ⟨f, hproj, hf0, hf_on⟩ := hγ
  obtain ⟨f', hproj', hf0', hf'_on⟩ := hγ'
  set K : Set ℝ := J ∩ J' with hK_def
  have hK_open : IsOpen K := hJ_open.inter hJ'_open
  have hK_conn : IsPreconnected K := by
    exact (hJ_conn.ordConnected.inter hJ'_conn.ordConnected).isPreconnected
  have h0K : (0 : ℝ) ∈ K := ⟨h0J, h0J'⟩
  have htK : t ∈ K := ⟨ht, htJ'⟩
  have heq := integralCurve_eqOn (I := I) g hK_open hK_conn h0K
    (hf_on.mono Set.inter_subset_left)
    (hf'_on.mono Set.inter_subset_right)
    (by rw [hf0, hf0'])
  calc
    maximalGeodesicChosenCurve (I := I) g p v ht_mem t = (f' t).proj := (hproj' t).symm
    _ = (f t).proj := congrArg (fun q => q.proj) (heq htK).symm
    _ = γ t := hproj t

end DifferentialGeometry.Geometry.Riemannian.Geodesic
end
end
-- ====== end DifferentialGeometry/Geometry/Geodesic/Maximal/Uniqueness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Geodesic/Maximal/Rescaling.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold Topology ContDiff

open TangentBundle
  (chartFiberCoord)

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Riemannian.Exponential

section ChartFiberCoordSelfApply

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma chartFiberCoord_mk_self (α : M) (v : E) :
    chartFiberCoord (I := I) α (⟨α, v⟩ : TangentBundle I M) = v := by
  classical
  change (trivializationAt E (TangentSpace I) α
      (⟨α, v⟩ : TangentBundle I M)).2 = v
  have hα_mem : α ∈ (chartAt H α).source := mem_chart_source H α
  have hα_source : α ∈ (extChartAt I α).source := by
    rw [extChartAt_source]; exact hα_mem
  have hbase : α ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hα_mem
  have hcore :
      (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ α =
      (tangentBundleCore I M).coordChange (achart H α) (achart H α) α :=
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (𝕜 := ℝ)
      (b₀ := α) (b := α) hα_mem
  have hself : ∀ w : E, tangentCoordChange I α α α w = w :=
    fun w => tangentCoordChange_self (I := I) (x := α) (z := α) (v := w) hα_source
  have hcore_at :
      ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ α) v = v := by
    rw [hcore]
    exact hself v
  have happly :
      ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ α) v =
      (trivializationAt E (TangentSpace I) α
        (⟨α, v⟩ : TangentBundle I M)).2 := by
    change ((trivializationAt E (TangentSpace I) α).linearMapAt ℝ α) v = _
    have hcoe :=
      (trivializationAt E (TangentSpace I) α).coe_linearMapAt_of_mem
        (R := ℝ) hbase
    exact congrFun hcoe v
  rw [← happly, hcore_at]

end ChartFiberCoordSelfApply

section ChartPushLiftAtZero

variable [I.Boundaryless]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma chartPushLift_zero_of_initial
    {f : ℝ → TangentBundle I M} {p : M} {v : E}
    (hf0 : f 0 = (⟨p, v⟩ : TangentBundle I M)) :
    chartPushLift (I := I) f 0 0 = (extChartAt I p p, v) := by
  classical
  rw [chartPushLift_self_pair (I := I) f 0]
  have hproj : (f 0).proj = p := by rw [hf0]
  have hfiber : chartFiberCoord (I := I) p (f 0) = v := by
    rw [hf0]; exact chartFiberCoord_mk_self (I := I) p v
  rw [hproj, hfiber]

end ChartPushLiftAtZero

section RescaledChartOrbit

variable [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartPushLift_rescaled_eventually_hasDerivAt_chartPhaseVF
    {g : SmoothRiemannianMetric I M} {p : M}
    {f_v : ℝ → TangentBundle I M}
    (hf_v0_proj : (f_v 0).proj = p)
    (hf_v_int : IsMIntegralCurveAt f_v
      (geodesicVectorFieldChart (I := I) g p) 0)
    (a : ℝ) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun s' : ℝ =>
          rescaleChartOrbit (E := E) a (chartPushLift (I := I) f_v 0 (a * s')))
        (chartPhaseVF (I := I) g p
          (rescaleChartOrbit (E := E) a (chartPushLift (I := I) f_v 0 (a * s)))) s := by
  classical
  have hcv_phase := chartPushLift_eventually_hasDerivAt_chartPhaseVF (I := I)
    (g := g) (α := p) (f := f_v) hf_v0_proj hf_v_int
  have hmul_cont : Continuous (fun s : ℝ => a * s) := continuous_const.mul continuous_id
  have hpull : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (chartPushLift (I := I) f_v 0)
        (chartPhaseVF (I := I) g p (chartPushLift (I := I) f_v 0 (a * s))) (a * s) := by
    have hnhds : (fun s : ℝ => a * s) ⁻¹' {t : ℝ | HasDerivAt (chartPushLift (I := I) f_v 0)
        (chartPhaseVF (I := I) g p (chartPushLift (I := I) f_v 0 t)) t} ∈ 𝓝 (0 : ℝ) := by
      apply hmul_cont.continuousAt.preimage_mem_nhds
      simp only [mul_zero]
      exact hcv_phase
    exact hnhds
  filter_upwards [hpull] with s hs
  exact hasDerivAt_rescaled_orbit (I := I) (g := g) (α := p)
    (c := chartPushLift (I := I) f_v 0) (s₀ := s) (a := a) hs

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma rescaled_chartPushLift_at_zero
    {f_v : ℝ → TangentBundle I M} {p : M} {v : E}
    (hf_v0 : f_v 0 = (⟨p, v⟩ : TangentBundle I M)) (a : ℝ) :
    rescaleChartOrbit (E := E) a (chartPushLift (I := I) f_v 0 (a * 0)) =
      (extChartAt I p p, a • v) := by
  classical
  rw [mul_zero]
  rw [chartPushLift_zero_of_initial (I := I) (f := f_v) (p := p) (v := v) hf_v0]
  rfl

end RescaledChartOrbit

section ChartCoordUniqueness

variable [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] in
lemma chartPushLift_av_phaseVF_and_target_interior
    {g : SmoothRiemannianMetric I M} {p : M} {a : ℝ} {v : E}
    {f_av : ℝ → TangentBundle I M}
    (hf_av0 : f_av 0 = (⟨p, a • v⟩ : TangentBundle I M))
    (hf_av_int : IsMIntegralCurveAt f_av
      (geodesicVectorFieldChart (I := I) g p) 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (chartPushLift (I := I) f_av 0)
        (chartPhaseVF (I := I) g p (chartPushLift (I := I) f_av 0 t)) t ∧
      chartPushLift (I := I) f_av 0 t ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
  have hproj : (f_av 0).proj = p := by rw [hf_av0]
  exact chartPushLift_eventually_hasDerivAt_chartPhaseVF_and_target_interior
    (I := I) (g := g) (α := p) (f := f_av) hproj hf_av_int

omit [NeZero (Module.finrank ℝ E)] in
lemma rescaled_chartPushLift_phaseVF_and_target_interior
    {g : SmoothRiemannianMetric I M} {p : M} {a : ℝ} {v : E}
    {f_v : ℝ → TangentBundle I M}
    (hf_v0 : f_v 0 = (⟨p, v⟩ : TangentBundle I M))
    (hf_v_int : IsMIntegralCurveAt f_v
      (geodesicVectorFieldChart (I := I) g p) 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun s' : ℝ =>
          rescaleChartOrbit (E := E) a (chartPushLift (I := I) f_v 0 (a * s')))
        (chartPhaseVF (I := I) g p
          (rescaleChartOrbit (E := E) a (chartPushLift (I := I) f_v 0 (a * s)))) s ∧
      rescaleChartOrbit (E := E) a (chartPushLift (I := I) f_v 0 (a * s)) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
  classical
  have hf_v0_proj : (f_v 0).proj = p := by rw [hf_v0]
  have hphase := chartPushLift_rescaled_eventually_hasDerivAt_chartPhaseVF
    (I := I) (g := g) (p := p) (f_v := f_v) hf_v0_proj hf_v_int a
  have hf_v_cont : ContinuousAt f_v 0 := hf_v_int.continuousAt
  have hπ_cont : Continuous
      (Bundle.TotalSpace.proj : TangentBundle I M → M) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hcomp_v : ContinuousAt (fun t => (f_v t).proj) 0 :=
    hπ_cont.continuousAt.comp hf_v_cont
  have hmul_cont : Continuous (fun s : ℝ => a * s) := continuous_const.mul continuous_id
  have hmul_cont_at0 : ContinuousAt (fun s : ℝ => a * s) 0 := hmul_cont.continuousAt
  have hcomp : ContinuousAt (fun s : ℝ => (f_v (a * s)).proj) 0 := by
    have hcomp_v' : ContinuousAt (fun t => (f_v t).proj) ((fun s : ℝ => a * s) 0) := by
      simp only [mul_zero]; exact hcomp_v
    exact hcomp_v'.comp hmul_cont_at0
  have hp_open : IsOpen (chartAt H p).source := (chartAt H p).open_source
  have hp_mem : p ∈ (chartAt H p).source := mem_chart_source H p
  have hp_nhds : (chartAt H p).source ∈ 𝓝 p := hp_open.mem_nhds hp_mem
  have hf_v_proj_at_0 : (f_v 0).proj = p := hf_v0_proj
  have hsrc_nhds : (fun s : ℝ => (f_v (a * s)).proj) ⁻¹' (chartAt H p).source ∈
      𝓝 (0 : ℝ) := by
    apply hcomp.preimage_mem_nhds
    have h_at_zero : (f_v (a * (0 : ℝ))).proj = p := by
      rw [mul_zero]; exact hf_v_proj_at_0
    rw [h_at_zero]
    exact hp_nhds
  filter_upwards [hphase, hsrc_nhds] with s hsphase hssrc
  refine ⟨hsphase, ?_⟩
  have hpair : chartPushLift (I := I) f_v 0 (a * s) =
      (extChartAt I p (f_v (a * s)).proj,
        chartFiberCoord (I := I) p (f_v (a * s))) := by
    have h_eq := chartPushLift_eq_pair (I := I) (f := f_v) (t₀ := 0) (t := a * s) ?_
    · rw [h_eq, hf_v_proj_at_0]
    · rw [hf_v_proj_at_0]; exact hssrc
  rw [hpair]
  refine ⟨?_, Set.mem_univ _⟩
  have h_target : extChartAt I p (f_v (a * s)).proj ∈ (extChartAt I p).target := by
    have h_source : (f_v (a * s)).proj ∈ (extChartAt I p).source := by
      rw [extChartAt_source]
      exact hssrc
    exact (extChartAt I p).map_source h_source
  exact extChartAt_target_subset_interior_of_boundaryless (I := I) p h_target

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushLift_rescaled_eq_chartPushLift_av_eventually
    {g : SmoothRiemannianMetric I M} {p : M} {a : ℝ} {v : E}
    {f_v f_av : ℝ → TangentBundle I M}
    (hf_v0 : f_v 0 = (⟨p, v⟩ : TangentBundle I M))
    (hf_v_int : IsMIntegralCurveAt f_v
      (geodesicVectorFieldChart (I := I) g p) 0)
    (hf_av0 : f_av 0 = (⟨p, a • v⟩ : TangentBundle I M))
    (hf_av_int : IsMIntegralCurveAt f_av
      (geodesicVectorFieldChart (I := I) g p) 0) :
    (fun s : ℝ =>
        rescaleChartOrbit (E := E) a (chartPushLift (I := I) f_v 0 (a * s)))
      =ᶠ[𝓝 (0 : ℝ)] chartPushLift (I := I) f_av 0 := by
  classical
  have hc_R0 : rescaleChartOrbit (E := E) a (chartPushLift (I := I) f_v 0 (a * 0)) =
      (extChartAt I p p, a • v) := rescaled_chartPushLift_at_zero (I := I) hf_v0 a
  have hc_av0 : chartPushLift (I := I) f_av 0 0 = (extChartAt I p p, a • v) :=
    chartPushLift_zero_of_initial (I := I) hf_av0
  have hz₀_target : (extChartAt I p p, a • v) ∈
      (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
    refine ⟨?_, Set.mem_univ _⟩
    have hp_source : p ∈ (extChartAt I p).source := by
      rw [extChartAt_source]; exact mem_chart_source H p
    have h_target : extChartAt I p p ∈ (extChartAt I p).target :=
      (extChartAt I p).map_source hp_source
    exact extChartAt_target_subset_interior_of_boundaryless (I := I) p h_target
  have hd_R := rescaled_chartPushLift_phaseVF_and_target_interior (I := I)
    (g := g) (p := p) (a := a) (v := v) (f_v := f_v) hf_v0 hf_v_int
  have hd_av := chartPushLift_av_phaseVF_and_target_interior (I := I)
    (g := g) (p := p) (a := a) (v := v) (f_av := f_av) hf_av0 hf_av_int
  exact chartPhaseVF_orbit_uniqueness (I := I) (g := g) (α := p)
    (c₁ := fun s : ℝ =>
        rescaleChartOrbit (E := E) a (chartPushLift (I := I) f_v 0 (a * s)))
    (c₂ := chartPushLift (I := I) f_av 0) (z₀ := (extChartAt I p p, a • v))
    hz₀_target hc_R0 hc_av0 hd_R hd_av

end ChartCoordUniqueness

section ManifoldProjection

variable [I.Boundaryless]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma rescaled_chartPushLift_fst
    {f_v : ℝ → TangentBundle I M} {p : M} {a : ℝ} {s : ℝ}
    (hf_v0_proj : (f_v 0).proj = p)
    (hs_source : (f_v (a * s)).proj ∈ (chartAt H p).source) :
    (rescaleChartOrbit (E := E) a (chartPushLift (I := I) f_v 0 (a * s))).1 =
      extChartAt I p (projectCurve (I := I) f_v (a * s)) := by
  classical
  have hfst : (chartPushLift (I := I) f_v 0 (a * s)).1 =
      extChartAt I p (f_v (a * s)).proj := by
    have h := chartPushLift_fst (I := I) (f := f_v) 0 (a * s) ?_
    · rw [show (f_v 0).proj = p from hf_v0_proj] at h
      exact h
    · rw [hf_v0_proj]; exact hs_source
  change ((chartPushLift (I := I) f_v 0 (a * s)).1, _).1 = _
  rw [hfst]; rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem projectCurve_rescale_eventually
    {g : SmoothRiemannianMetric I M} {p : M} {a : ℝ} {v : E}
    {f_v f_av : ℝ → TangentBundle I M}
    (hf_v0 : f_v 0 = (⟨p, v⟩ : TangentBundle I M))
    (hf_v_int : IsMIntegralCurveAt f_v
      (geodesicVectorFieldChart (I := I) g p) 0)
    (hf_av0 : f_av 0 = (⟨p, a • v⟩ : TangentBundle I M))
    (hf_av_int : IsMIntegralCurveAt f_av
      (geodesicVectorFieldChart (I := I) g p) 0) :
    (fun s : ℝ => projectCurve (I := I) f_v (a * s))
      =ᶠ[𝓝 (0 : ℝ)] projectCurve (I := I) f_av := by
  classical
  have heq := chartPushLift_rescaled_eq_chartPushLift_av_eventually
    (I := I) (g := g) (p := p) (a := a) (v := v)
    (f_v := f_v) (f_av := f_av) hf_v0 hf_v_int hf_av0 hf_av_int
  have hf_v_cont : ContinuousAt f_v 0 := hf_v_int.continuousAt
  have hf_av_cont : ContinuousAt f_av 0 := hf_av_int.continuousAt
  have hπ_cont : Continuous
      (Bundle.TotalSpace.proj : TangentBundle I M → M) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hcomp_v : ContinuousAt (fun t => (f_v t).proj) 0 :=
    hπ_cont.continuousAt.comp hf_v_cont
  have hcomp_av : ContinuousAt (fun s => (f_av s).proj) 0 :=
    hπ_cont.continuousAt.comp hf_av_cont
  have hmul_cont : Continuous (fun s : ℝ => a * s) := continuous_const.mul continuous_id
  have hmul_cont_at0 : ContinuousAt (fun s : ℝ => a * s) 0 := hmul_cont.continuousAt
  have hcomp_v_mul : ContinuousAt (fun s : ℝ => (f_v (a * s)).proj) 0 := by
    have hcomp_v' : ContinuousAt (fun t => (f_v t).proj) ((fun s : ℝ => a * s) 0) := by
      simp only [mul_zero]; exact hcomp_v
    exact hcomp_v'.comp hmul_cont_at0
  have hp_open : IsOpen (chartAt H p).source := (chartAt H p).open_source
  have hp_mem : p ∈ (chartAt H p).source := mem_chart_source H p
  have hp_nhds : (chartAt H p).source ∈ 𝓝 p := hp_open.mem_nhds hp_mem
  have hf_v0_proj : (f_v 0).proj = p := by rw [hf_v0]
  have hf_av0_proj : (f_av 0).proj = p := by rw [hf_av0]
  have hsrc_v : (fun s : ℝ => (f_v (a * s)).proj) ⁻¹' (chartAt H p).source ∈
      𝓝 (0 : ℝ) := by
    apply hcomp_v_mul.preimage_mem_nhds
    have h_at_zero : (f_v (a * (0 : ℝ))).proj = p := by
      rw [mul_zero]; exact hf_v0_proj
    rw [h_at_zero]
    exact hp_nhds
  have hsrc_av : (fun s : ℝ => (f_av s).proj) ⁻¹' (chartAt H p).source ∈
      𝓝 (0 : ℝ) := by
    apply hcomp_av.preimage_mem_nhds
    rw [hf_av0_proj]
    exact hp_nhds
  filter_upwards [heq, hsrc_v, hsrc_av] with s hs_eq hs_v hs_av
  have h_fst_eq : (rescaleChartOrbit (E := E) a (chartPushLift (I := I) f_v 0 (a * s))).1 =
      (chartPushLift (I := I) f_av 0 s).1 := by
    have := congrArg Prod.fst hs_eq
    exact this
  have hlhs := rescaled_chartPushLift_fst (I := I) (f_v := f_v) (p := p)
    (a := a) (s := s) hf_v0_proj hs_v
  have hrhs : (chartPushLift (I := I) f_av 0 s).1 =
      extChartAt I p (f_av s).proj := by
    have h := chartPushLift_fst (I := I) (f := f_av) 0 s ?_
    · rw [show (f_av 0).proj = p from hf_av0_proj] at h
      exact h
    · rw [hf_av0_proj]; exact hs_av
  rw [hlhs] at h_fst_eq
  rw [hrhs] at h_fst_eq
  have hv_source : projectCurve (I := I) f_v (a * s) ∈ (extChartAt I p).source := by
    rw [extChartAt_source, projectCurve_apply]; exact hs_v
  have hav_source : (f_av s).proj ∈ (extChartAt I p).source := by
    rw [extChartAt_source]; exact hs_av
  have hlhs_inv : (extChartAt I p).symm (extChartAt I p
      (projectCurve (I := I) f_v (a * s))) =
      projectCurve (I := I) f_v (a * s) :=
    (extChartAt I p).left_inv hv_source
  have hrhs_inv : (extChartAt I p).symm (extChartAt I p
      (f_av s).proj) = (f_av s).proj :=
    (extChartAt I p).left_inv hav_source
  have h_inv := congrArg (extChartAt I p).symm h_fst_eq
  rw [hlhs_inv, hrhs_inv] at h_inv
  change projectCurve (I := I) f_v (a * s) = projectCurve (I := I) f_av s
  rw [projectCurve_apply]
  exact h_inv

end ManifoldProjection

section ChosenCurveRescaling

variable [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalGeodesicChosenCurve_rescale_eventually
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) (a : ℝ)
    (ha_dom : a ∈ maximalGeodesicInterval (I := I) g p v)
    (h1_dom : (1 : ℝ) ∈ maximalGeodesicInterval (I := I) g p (a • v)) :
    (fun s : ℝ =>
        maximalGeodesicChosenCurve (I := I) g p v ha_dom (a * s))
      =ᶠ[𝓝 (0 : ℝ)] maximalGeodesicChosenCurve (I := I) g p (a • v) h1_dom := by
  classical
  obtain ⟨J_v, _hJv_open, _hJv_conn, _h0_Jv, _ha_Jv, hwit_v⟩ :=
    maximalGeodesicChosenCurve_spec (I := I) g p v ha_dom
  obtain ⟨J_av, _hJav_open, _hJav_conn, _h0_Jav, _h1_Jav, hwit_av⟩ :=
    maximalGeodesicChosenCurve_spec (I := I) g p (a • v) h1_dom
  obtain ⟨f_v, hproj_v, hf_v0, hf_v_int_on⟩ := hwit_v
  obtain ⟨f_av, hproj_av, hf_av0, hf_av_int_on⟩ := hwit_av
  have hf_v_int : IsMIntegralCurveAt f_v
      (geodesicVectorFieldChart (I := I) g p) 0 :=
    (isMIntegralCurveAt_geodesicVectorFieldChart_iff g p
      (by rw [hf_v0]; exact mem_chart_source H p)).mpr
      (hf_v_int_on.isMIntegralCurveAt (_hJv_open.mem_nhds _h0_Jv))
  have hf_av_int : IsMIntegralCurveAt f_av
      (geodesicVectorFieldChart (I := I) g p) 0 :=
    (isMIntegralCurveAt_geodesicVectorFieldChart_iff g p
      (by rw [hf_av0]; exact mem_chart_source H p)).mpr
      (hf_av_int_on.isMIntegralCurveAt (_hJav_open.mem_nhds _h0_Jav))
  have hrescale := projectCurve_rescale_eventually (I := I)
    (g := g) (p := p) (a := a) (v := (v : E))
    (f_v := f_v) (f_av := f_av) hf_v0 hf_v_int hf_av0 hf_av_int
  filter_upwards [hrescale] with s hs
  rw [projectCurve_apply, projectCurve_apply] at hs
  rw [← hproj_v (a * s), ← hproj_av s]
  exact hs

end ChosenCurveRescaling

section RescaleAtOneSmallScale

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalGeodesicChosenCurve_rescale_at_one
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) (a : ℝ)
    (ha_dom : a ∈ maximalGeodesicInterval (I := I) g p v)
    (h1_dom : (1 : ℝ) ∈ maximalGeodesicInterval (I := I) g p (a • v))
    (h1_in : (1 : ℝ) ∈ {s : ℝ |
        maximalGeodesicChosenCurve (I := I) g p v ha_dom (a * s) =
          maximalGeodesicChosenCurve (I := I) g p (a • v) h1_dom s}) :
    maximalGeodesicChosenCurve (I := I) g p (a • v) h1_dom 1 =
      maximalGeodesicChosenCurve (I := I) g p v ha_dom a := by
  have h := h1_in
  simp only [Set.mem_ofPred_eq, mul_one] at h
  exact h.symm

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalGeodesic_rescale_at_one_of_agreement
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) (a : ℝ)
    (ha_dom : a ∈ maximalGeodesicInterval (I := I) g p v)
    (h1_dom : (1 : ℝ) ∈ maximalGeodesicInterval (I := I) g p (a • v))
    (h1_in : (1 : ℝ) ∈ {s : ℝ |
        maximalGeodesicChosenCurve (I := I) g p v ha_dom (a * s) =
          maximalGeodesicChosenCurve (I := I) g p (a • v) h1_dom s}) :
    maximalGeodesic (I := I) g p (a • v) 1 =
      maximalGeodesic (I := I) g p v a := by
  rw [maximalGeodesic_of_mem (I := I) (g := g) (p := p) (v := a • v) h1_dom]
  rw [maximalGeodesic_of_mem (I := I) (g := g) (p := p) (v := v) ha_dom]
  exact maximalGeodesicChosenCurve_rescale_at_one (I := I)
    g p v a ha_dom h1_dom h1_in

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalGeodesic_rescale_at_one
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) (a : ℝ)
    (ha_dom : a ∈ maximalGeodesicInterval (I := I) g p v)
    (h1_dom : (1 : ℝ) ∈ maximalGeodesicInterval (I := I) g p (a • v))
    (h1_in_agreement : (1 : ℝ) ∈ {s : ℝ |
        maximalGeodesicChosenCurve (I := I) g p v ha_dom (a * s) =
          maximalGeodesicChosenCurve (I := I) g p (a • v) h1_dom s}) :
    maximalGeodesic (I := I) g p (a • v) 1 =
      maximalGeodesic (I := I) g p v a :=
  maximalGeodesic_rescale_at_one_of_agreement (I := I) g p v a ha_dom h1_dom
    h1_in_agreement

end RescaleAtOneSmallScale

section

variable [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] in
theorem IsGeodesicOnWithInitial.comp_mul
    {g : SmoothRiemannianMetric I M} {γ : ℝ → M} {S : Set ℝ}
    {p : M} {v : TangentSpace I p}
    (hγ : IsGeodesicOnWithInitial g γ S p v) (c : ℝ) :
    IsGeodesicOnWithInitial g (fun t => γ (c * t))
      ((fun t => c * t) ⁻¹' S) p (c • v) := by
  obtain ⟨f, hproj, hf0, hf⟩ := hγ
  refine ⟨fun t => ⟨(f (c * t)).proj, c • (f (c * t)).snd⟩,
    fun t => hproj (c * t), ?_, ?_⟩
  · change (⟨(f (c * 0)).proj, c • (f (c * 0)).snd⟩ : TangentBundle I M) = _
    rw [mul_zero, hf0]
  · have hs := isMIntegralCurveOn_geodesicVectorField_comp_affine g hf c 0
    have heq : (fun s : ℝ =>
        (⟨(f (c * s + 0)).proj, c • (f (c * s + 0)).snd⟩ : TangentBundle I M)) =
        (fun s : ℝ => ⟨(f (c * s)).proj, c • (f (c * s)).snd⟩) := by
      funext s
      rw [add_zero]
    rw [heq] at hs
    have hset : {s : ℝ | c * s + 0 ∈ S} = ((fun s : ℝ => c * s) ⁻¹' S) := by
      ext s
      change (c * s + 0 ∈ S) ↔ (c * s ∈ S)
      rw [add_zero]
    rw [hset] at hs
    exact hs

omit [NeZero (Module.finrank ℝ E)] in
theorem HasGeodesicAt.smul
    {g : SmoothRiemannianMetric I M} {p : M} {v : TangentSpace I p} {c t : ℝ}
    (h : HasGeodesicAt g p v (c * t)) : HasGeodesicAt g p (c • v) t := by
  obtain ⟨γ, J, hJ, hconn, h0, ht, hγ⟩ := h
  refine ⟨_, (fun s => c * s) ⁻¹' J,
    hJ.preimage (continuous_const.mul continuous_id), ?_, ?_, ht, hγ.comp_mul c⟩
  · rcases le_total 0 c with hc | hc
    · exact (hconn.ordConnected.preimage_mono
        (fun _ _ hst => mul_le_mul_of_nonneg_left hst hc)).isPreconnected
    · exact (hconn.ordConnected.preimage_anti
        (fun _ _ hst => mul_le_mul_of_nonpos_left hst hc)).isPreconnected
  · simpa only [mem_preimage, mul_zero] using h0

omit [NeZero (Module.finrank ℝ E)] in
theorem mem_maximalGeodesicInterval_smul_iff
    {g : SmoothRiemannianMetric I M} {p : M} {v : TangentSpace I p} {c t : ℝ} :
    t ∈ maximalGeodesicInterval g p (c • v) ↔ c * t ∈ maximalGeodesicInterval g p v := by
  by_cases hc : c = 0
  · subst c
    exact iff_of_true
      (by
        change HasGeodesicAt g p (0 • v) t
        simpa only [zero_smul] using Exponential.hasGeodesicAt_zero_all_times g p t)
      (by simpa only [zero_mul] using zero_mem_maximalGeodesicInterval g p v)
  change HasGeodesicAt g p (c • v) t ↔ HasGeodesicAt g p v (c * t)
  constructor
  · intro h
    have h' : HasGeodesicAt g p (c • v) (c⁻¹ * (c * t)) := by
      simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using h
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h'.smul
  · exact HasGeodesicAt.smul

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalGeodesic_smul [T2Space (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) (c t : ℝ) :
    maximalGeodesic g p (c • v) t = maximalGeodesic g p v (c * t) := by
  by_cases h : c * t ∈ maximalGeodesicInterval g p v
  swap
  · have h' : t ∉ maximalGeodesicInterval g p (c • v) :=
      fun ht => h (mem_maximalGeodesicInterval_smul_iff.mp ht)
    rw [maximalGeodesic_of_not_mem h', maximalGeodesic_of_not_mem h]
  obtain ⟨γ, J, hJ, hconn, h0, ht, hγ⟩ := h
  have hp : IsPreconnected ((fun s => c * s) ⁻¹' J) := by
    rcases le_total 0 c with hc | hc
    · exact (hconn.ordConnected.preimage_mono
        (fun _ _ hst => mul_le_mul_of_nonneg_left hst hc)).isPreconnected
    · exact (hconn.ordConnected.preimage_anti
        (fun _ _ hst => mul_le_mul_of_nonpos_left hst hc)).isPreconnected
  have h0' : (0 : ℝ) ∈ (fun s => c * s) ⁻¹' J := by
    simpa only [mem_preimage, mul_zero] using h0
  exact (maximalGeodesic_eqOn g (hJ.preimage (continuous_const.mul continuous_id))
    hp h0' (hγ.comp_mul c) ht).trans (maximalGeodesic_eqOn g hJ hconn h0 hγ ht).symm

end

end Geodesic
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Geodesic/Maximal/Rescaling.lean ======
