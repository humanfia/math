-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Exponential/ChartFlow/Coordinates/Chart.lean, DifferentialGeometry/Geometry/Exponential/ChartFlow/Coordinates/VectorField.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Submission.DG.Geometry.Geodesic.Equation.Basic
import Submission.DG.Geometry.Geodesic.Local.Existence
import Submission.DG.Geometry.Geodesic.Maximal.Interval
import Submission.DG.Geometry.Geodesic.Flow.ChartPhase
import Submission.DG.Geometry.Exponential.ChartFlow.Orbit.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Exponential/ChartFlow/Coordinates/Chart.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

open TangentBundle
  (chartFiberCoord chartFiberCoord_self_zero extChartAt_tangent_eq_at_proj
    extChartAt_tangent_zero_apply_chartFiber)

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Integral.Measure

section ChartPushLiftDecomposition

variable [I.Boundaryless]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartPushLift_eq_pair
    {f : ℝ → TangentBundle I M} (t₀ t : ℝ)
    (ht : (f t).proj ∈ (chartAt H (f t₀).proj).source) :
    chartPushLift (I := I) f t₀ t =
      (extChartAt I (f t₀).proj (f t).proj,
        chartFiberCoord (I := I) (f t₀).proj (f t)) := by
  classical
  unfold chartPushLift
  rw [extChartAt_tangent_eq_at_proj (I := I) (f t₀)]
  exact extChartAt_tangent_zero_apply_chartFiber (I := I) (f t₀).proj ht

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartPushLift_fst
    {f : ℝ → TangentBundle I M} (t₀ t : ℝ)
    (ht : (f t).proj ∈ (chartAt H (f t₀).proj).source) :
    (chartPushLift (I := I) f t₀ t).1 = extChartAt I (f t₀).proj (f t).proj := by
  rw [chartPushLift_eq_pair (I := I) t₀ t ht]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartPushLift_snd
    {f : ℝ → TangentBundle I M} (t₀ t : ℝ)
    (ht : (f t).proj ∈ (chartAt H (f t₀).proj).source) :
    (chartPushLift (I := I) f t₀ t).2 = chartFiberCoord (I := I) (f t₀).proj (f t) := by
  rw [chartPushLift_eq_pair (I := I) t₀ t ht]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartPushLift_self_pair
    (f : ℝ → TangentBundle I M) (t₀ : ℝ) :
    chartPushLift (I := I) f t₀ t₀ =
      (extChartAt I (f t₀).proj (f t₀).proj,
        chartFiberCoord (I := I) (f t₀).proj (f t₀)) := by
  classical
  apply chartPushLift_eq_pair
  exact mem_chart_source H (f t₀).proj

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartPushLift_self_apply_at_zero_section
    {f : ℝ → TangentBundle I M} {α : M} (t₀ : ℝ)
    (hf : f t₀ = (⟨α, (0 : E)⟩ : TangentBundle I M)) :
    chartPushLift (I := I) f t₀ t₀ = (extChartAt I α α, (0 : E)) := by
  classical
  rw [chartPushLift_self_pair (I := I) f t₀]
  have hproj : (f t₀).proj = α := by rw [hf]
  rw [hproj]
  have hfiber : chartFiberCoord (I := I) α (f t₀) = (0 : E) := by
    rw [hf]
    exact chartFiberCoord_self_zero (I := I) α
  rw [hfiber]

end ChartPushLiftDecomposition

section HeadlineBridge

variable [I.Boundaryless] [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedFlow_eq_lift_proj_eventually
    (g : SmoothRiemannianMetric I M) (p : M) (v_chart : E)
    {f : ℝ → TangentBundle I M}
    (hf0_proj : (f 0).proj = p)
    (hf0_fiber : chartFiberCoord (I := I) p (f 0) = v_chart)
    (hf_chart_source_eventually : ∀ᶠ t in 𝓝 (0 : ℝ),
      (f t).proj ∈ (chartAt H p).source)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (chartPushLift (I := I) f 0)
        (chartPhaseVF (I := I) g p (chartPushLift (I := I) f 0 t)) t ∧
      chartPushLift (I := I) f 0 t ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :
    ∃ (Φ : (E × E) × ℝ → E × E),
      Φ (((extChartAt I p p, v_chart) : E × E), 0) =
        (extChartAt I p p, v_chart) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        (f t).proj = chartFlowGeodesicCurve (I := I) Φ p v_chart t) := by
  classical
  set c : ℝ → E × E := chartPushLift (I := I) f 0 with hc_def
  have hc0 : c 0 = ((extChartAt I p p, v_chart) : E × E) := by
    have hf0_source : (f 0).proj ∈ (chartAt H p).source := by
      rw [hf0_proj]; exact mem_chart_source H p
    rw [hc_def, chartPushLift_eq_pair (I := I) 0 0]
    · have hproj : (f 0).proj = p := hf0_proj
      rw [hproj, hf0_fiber]
    · rw [hf0_proj]; exact mem_chart_source H p
  obtain ⟨Φ, hΦ_initial, hc_eq_orbit⟩ :=
    exists_chartFlow_orbit_eq_chartPhase_solution_eventually
      (I := I) (g := g) (p := p) (v_chart := v_chart) (c := c) hc0 hd
  refine ⟨Φ, hΦ_initial, ?_⟩
  filter_upwards [hc_eq_orbit, hf_chart_source_eventually] with t ht_eq ht_source
  have hc_fst : (c t).1 = extChartAt I p (f t).proj := by
    rw [hc_def]
    have h := chartPushLift_fst (I := I) (f := f) 0 t ?_
    · rw [show (f 0).proj = p from hf0_proj] at h
      exact h
    · rw [hf0_proj]; exact ht_source
  have h_orbit_fst :
      (Φ (((extChartAt I p p, v_chart) : E × E), t)).1 =
        extChartAt I p (f t).proj := by
    have := congrArg Prod.fst ht_eq
    rw [hc_fst] at this
    exact this.symm
  unfold chartFlowGeodesicCurve chartFlowOrbit
  rw [h_orbit_fst]
  have ht_source' : (f t).proj ∈ (extChartAt I p).source := by
    rw [extChartAt_source]; exact ht_source
  exact ((extChartAt I p).left_inv ht_source').symm

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_chartFlowGeodesicCurve_eventually_eq_of_chart_phase
    (g : SmoothRiemannianMetric I M) (p : M) (v_chart : E)
    {γ : ℝ → M}
    {f : ℝ → TangentBundle I M}
    (hproj : ∀ t, (f t).proj = γ t)
    (hf0 : f 0 = (⟨p, v_chart⟩ : TangentBundle I M))
    (hf_int_at0 : IsMIntegralCurveAt f
      (geodesicVectorFieldChart (I := I) g p) 0)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (chartPushLift (I := I) f 0)
        (chartPhaseVF (I := I) g p (chartPushLift (I := I) f 0 t)) t ∧
      chartPushLift (I := I) f 0 t ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :
    ∃ (Φ : (E × E) × ℝ → E × E),
      Φ (((extChartAt I p p, v_chart) : E × E), 0) =
        (extChartAt I p p, v_chart) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        γ t = chartFlowGeodesicCurve (I := I) Φ p v_chart t) := by
  classical
  have hf0_proj : (f 0).proj = p := by rw [hf0]
  have hf0_fiber : chartFiberCoord (I := I) p (f 0) = v_chart := by
    rw [hf0]
    change (trivializationAt E (TangentSpace I) p
        (⟨p, v_chart⟩ : TangentBundle I M)).2 = v_chart
    have hp_mem : p ∈ (chartAt H p).source := mem_chart_source H p
    have hp_source : p ∈ (extChartAt I p).source := by
      rw [extChartAt_source]; exact hp_mem
    have hbase : p ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hp_mem
    have hcore :
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p =
        (tangentBundleCore I M).coordChange (achart H p) (achart H p) p :=
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (𝕜 := ℝ)
        (b₀ := p) (b := p) hp_mem
    have hself : ∀ v : E, tangentCoordChange I p p p v = v :=
      fun v => tangentCoordChange_self (I := I) (x := p) (z := p) (v := v) hp_source
    have hcore_at :
        ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p) v_chart =
        v_chart := by
      rw [hcore]
      exact hself v_chart
    have happly :
        ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p) v_chart =
        (trivializationAt E (TangentSpace I) p
          (⟨p, v_chart⟩ : TangentBundle I M)).2 := by
      change ((trivializationAt E (TangentSpace I) p).linearMapAt ℝ p) v_chart = _
      have hcoe :=
        (trivializationAt E (TangentSpace I) p).coe_linearMapAt_of_mem
          (R := ℝ) hbase
      exact congrFun hcoe v_chart
    rw [← happly, hcore_at]
  have hf_cont_at0 : ContinuousAt f 0 := hf_int_at0.continuousAt
  have hf_chart_source_eventually : ∀ᶠ t in 𝓝 (0 : ℝ),
      (f t).proj ∈ (chartAt H p).source := by
    have hπ_cont : Continuous
        (Bundle.TotalSpace.proj : TangentBundle I M → M) :=
      FiberBundle.continuous_proj E (TangentSpace I)
    have hcomp : ContinuousAt (fun t => (f t).proj) 0 :=
      hπ_cont.continuousAt.comp hf_cont_at0
    have hp_open : IsOpen (chartAt H p).source := (chartAt H p).open_source
    have hp_mem : p ∈ (chartAt H p).source := mem_chart_source H p
    have hp_nhds : (chartAt H p).source ∈ 𝓝 p := hp_open.mem_nhds hp_mem
    have hpf0 : (f 0).proj = p := hf0_proj
    have : (fun t => (f t).proj) ⁻¹' (chartAt H p).source ∈ 𝓝 (0 : ℝ) := by
      apply hcomp.preimage_mem_nhds
      rw [hpf0]
      exact hp_nhds
    exact this
  obtain ⟨Φ, hΦ_initial, hev⟩ :=
    chartPushedFlow_eq_lift_proj_eventually
      (I := I) (g := g) (p := p) (v_chart := v_chart) (f := f)
      hf0_proj hf0_fiber hf_chart_source_eventually hd
  refine ⟨Φ, hΦ_initial, ?_⟩
  filter_upwards [hev] with t ht
  rw [← hproj t]
  exact ht

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedFlow_eq_maximalGeodesicChosenCurve_eventually_of_chart_phase
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    {t₁ : ℝ} (ht₁ : t₁ ∈ maximalGeodesicInterval (I := I) g p v)
    {f : ℝ → TangentBundle I M}
    (hproj_chosen : ∀ t, (f t).proj =
      maximalGeodesicChosenCurve (I := I) g p v ht₁ t)
    (hf0 : f 0 = (⟨p, v⟩ : TangentBundle I M))
    (hf_int_at0 : IsMIntegralCurveAt f
      (geodesicVectorFieldChart (I := I) g p) 0)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (chartPushLift (I := I) f 0)
        (chartPhaseVF (I := I) g p (chartPushLift (I := I) f 0 t)) t ∧
      chartPushLift (I := I) f 0 t ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :
    ∃ (Φ : (E × E) × ℝ → E × E),
      Φ (((extChartAt I p p, (v : E)) : E × E), 0) =
        (extChartAt I p p, (v : E)) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        maximalGeodesicChosenCurve (I := I) g p v ht₁ t =
          chartFlowGeodesicCurve (I := I) Φ p (v : E) t) :=
  exists_chartFlowGeodesicCurve_eventually_eq_of_chart_phase
    (I := I) (g := g) (p := p) (v_chart := (v : E))
    (γ := maximalGeodesicChosenCurve (I := I) g p v ht₁)
    (f := f) hproj_chosen hf0 hf_int_at0 hd

end HeadlineBridge

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/ChartFlow/Coordinates/Chart.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/ChartFlow/Coordinates/VectorField.lean ======
section



open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

open TangentBundle
  (chartFiberCoord)

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

section AchartEquality

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma achart_modelProd_eq_of_proj_eq {q₁ q₂ : TangentBundle I M}
    (h : q₁.proj = q₂.proj) :
    achart (ModelProd H E) q₁ = achart (ModelProd H E) q₂ := by
  refine Subtype.ext ?_
  change chartAt (ModelProd H E) q₁ = chartAt (ModelProd H E) q₂
  rw [TangentBundle.chartAt q₁, TangentBundle.chartAt q₂, h]

end AchartEquality

section TangentCoordChange

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma mem_chartAt_modelProd_zero_source_iff
    (α : M) (q : TangentBundle I M) :
    q ∈ (chartAt (ModelProd H E) (⟨α, (0 : E)⟩ : TangentBundle I M)).source ↔
      q.proj ∈ (chartAt H α).source := by
  exact TangentBundle.mem_chart_source_iff (I := I) (M := M) q
    (⟨α, (0 : E)⟩ : TangentBundle I M)

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma trivializationAt_tangent_continuousLinearMapAt_eq_coordChange
    (α : M) (q : TangentBundle I M)
    (hq : q.proj ∈ (chartAt H α).source) :
    (trivializationAt (E × E) (TangentSpace I.tangent)
        (⟨α, (0 : E)⟩ : TangentBundle I M)).continuousLinearMapAt ℝ q =
      (tangentBundleCore I.tangent (TangentBundle I M)).coordChange
        (achart (ModelProd H E) q)
        (achart (ModelProd H E) (⟨α, (0 : E)⟩ : TangentBundle I M)) q := by
  have hq_source : q ∈
      (chartAt (ModelProd H E) (⟨α, (0 : E)⟩ : TangentBundle I M)).source :=
    (mem_chartAt_modelProd_zero_source_iff (I := I) α q).mpr hq
  exact TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
    (𝕜 := ℝ) (b₀ := (⟨α, (0 : E)⟩ : TangentBundle I M)) (b := q) hq_source

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma tangentCoordChange_tangent_eq_triv
    (α : M) (q : TangentBundle I M)
    (hq : q.proj ∈ (chartAt H α).source) (V : E × E) :
    tangentCoordChange I.tangent q
        (⟨α, (0 : TangentSpace I α)⟩ : TangentBundle I M) q V =
      (trivializationAt (E × E) (TangentSpace I.tangent)
        (⟨α, (0 : TangentSpace I α)⟩ : TangentBundle I M)).continuousLinearMapAt ℝ q
          ((tangentSpaceModelContinuousLinearEquiv (I := I.tangent) q).symm V) := by
  have hcore :=
    trivializationAt_tangent_continuousLinearMapAt_eq_coordChange (I := I) α q hq
  have h_at := DFunLike.congr_fun hcore
    ((tangentSpaceModelContinuousLinearEquiv (I := I.tangent) q).symm V)
  change (trivializationAt (E × E) (TangentSpace I.tangent)
      (⟨α, (0 : TangentSpace I α)⟩ : TangentBundle I M)).continuousLinearMapAt ℝ q
        ((tangentSpaceModelContinuousLinearEquiv (I := I.tangent) q).symm V) =
    tangentCoordChange I.tangent q
      (⟨α, (0 : TangentSpace I α)⟩ : TangentBundle I M) q V at h_at
  exact h_at.symm

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma tangentCoordChange_tangent_symm_apply
    (α : M) (q : TangentBundle I M)
    (hq : q.proj ∈ (chartAt H α).source) (v_fiber : E × E) :
    tangentCoordChange I.tangent q
        (⟨α, (0 : TangentSpace I α)⟩ : TangentBundle I M) q
      (tangentSpaceModelContinuousLinearEquiv (I := I.tangent) q
        ((trivializationAt (E × E) (TangentSpace I.tangent)
          (⟨α, (0 : TangentSpace I α)⟩ : TangentBundle I M)).symm q v_fiber)) = v_fiber := by
  classical
  have hq_base : q ∈ (trivializationAt (E × E) (TangentSpace I.tangent)
      (⟨α, (0 : TangentSpace I α)⟩ : TangentBundle I M)).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact (mem_chartAt_modelProd_zero_source_iff (I := I) α q).mpr hq
  rw [tangentCoordChange_tangent_eq_triv (I := I) α q hq]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  set e := trivializationAt (E × E) (TangentSpace I.tangent)
    (⟨α, (0 : TangentSpace I α)⟩ : TangentBundle I M)
  have hsymm : e.symm q v_fiber = e.symmL ℝ q v_fiber := by
    exact (e.symmL_apply hq_base v_fiber).symm
  rw [hsymm]
  exact e.continuousLinearMapAt_symmL hq_base v_fiber

omit [NeZero (Module.finrank ℝ E)] in
lemma tangentCoordChange_tangent_geodesicVF
    (g : SmoothRiemannianMetric I M) (α : M) (q : TangentBundle I M)
    (hq : q.proj ∈ (chartAt H α).source) :
    tangentCoordChange I.tangent q
        (⟨α, (0 : TangentSpace I α)⟩ : TangentBundle I M) q
      (tangentSpaceModelContinuousLinearEquiv (I := I.tangent) q
        (geodesicVectorFieldChart (I := I) g α q)) =
        geodesicVectorFieldChartFiber (I := I) g α q := by
  unfold geodesicVectorFieldChart
  have hq_base : q ∈ (trivializationAt (E × E) (TangentSpace I.tangent)
      (⟨α, (0 : TangentSpace I α)⟩ : TangentBundle I M)).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact (mem_chartAt_modelProd_zero_source_iff (I := I) α q).mpr hq
  change tangentCoordChange I.tangent q
      (⟨α, (0 : TangentSpace I α)⟩ : TangentBundle I M) q
      (tangentSpaceModelContinuousLinearEquiv (I := I.tangent) q
        ((trivializationAt (E × E) (TangentSpace I.tangent)
          (⟨α, (0 : TangentSpace I α)⟩ : TangentBundle I M)).symmL ℝ q
            (geodesicVectorFieldChartFiber (I := I) g α q))) =
    geodesicVectorFieldChartFiber (I := I) g α q
  rw [Trivialization.symmL_apply _ hq_base]
  exact tangentCoordChange_tangent_symm_apply (I := I) α q hq
    (geodesicVectorFieldChartFiber (I := I) g α q)

end TangentCoordChange

section ChartPushVFEq

variable [I.Boundaryless]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma achart_modelProd_f0_eq
    {f : ℝ → TangentBundle I M} {α : M}
    (hf0_proj : (f 0).proj = α) :
    achart (ModelProd H E) (f 0) =
      achart (ModelProd H E) (⟨α, (0 : E)⟩ : TangentBundle I M) := by
  apply achart_modelProd_eq_of_proj_eq (I := I)
  exact hf0_proj

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tangentCoordChange_tangent_f0_eq
    {f : ℝ → TangentBundle I M} {α : M}
    (hf0_proj : (f 0).proj = α) (q : TangentBundle I M) :
    tangentCoordChange I.tangent q (f 0) q =
      tangentCoordChange I.tangent q (⟨α, (0 : E)⟩ : TangentBundle I M) q := by
  change (tangentBundleCore I.tangent (TangentBundle I M)).coordChange
      (achart (ModelProd H E) q) (achart (ModelProd H E) (f 0)) q =
    (tangentBundleCore I.tangent (TangentBundle I M)).coordChange
      (achart (ModelProd H E) q)
      (achart (ModelProd H E) (⟨α, (0 : E)⟩ : TangentBundle I M)) q
  rw [achart_modelProd_f0_eq (I := I) (f := f) (α := α) hf0_proj]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartPushVF_eq_geodesicVectorFieldChartFiber
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : ℝ → TangentBundle I M} (hf0_proj : (f 0).proj = α)
    (t : ℝ) (ht : (f t).proj ∈ (chartAt H α).source) :
    chartPushVF (I := I) g α f 0 t =
      geodesicVectorFieldChartFiber (I := I) g α (f t) := by
  unfold chartPushVF
  rw [tangentCoordChange_tangent_f0_eq (I := I) hf0_proj (f t)]
  exact tangentCoordChange_tangent_geodesicVF (I := I) g α (f t) ht

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem geodesicVectorFieldChartFiber_eq_chartPhaseVF
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : ℝ → TangentBundle I M} (hf0_proj : (f 0).proj = α)
    (t : ℝ) (ht : (f t).proj ∈ (chartAt H α).source) :
    geodesicVectorFieldChartFiber (I := I) g α (f t) =
      chartPhaseVF (I := I) g α (chartPushLift (I := I) f 0 t) := by
  classical
  have hpair : chartPushLift (I := I) f 0 t =
      (extChartAt I α (f t).proj, chartFiberCoord (I := I) α (f t)) := by
    have h_eq := chartPushLift_eq_pair (I := I) (f := f) (t₀ := 0) (t := t) ?_
    · rw [h_eq]
      rw [hf0_proj]
    · rw [hf0_proj]; exact ht
  rw [hpair]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartPushVF_eq_chartPhaseVF
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : ℝ → TangentBundle I M} (hf0_proj : (f 0).proj = α)
    (t : ℝ) (ht : (f t).proj ∈ (chartAt H α).source) :
    chartPushVF (I := I) g α f 0 t =
      chartPhaseVF (I := I) g α (chartPushLift (I := I) f 0 t) := by
  rw [chartPushVF_eq_geodesicVectorFieldChartFiber (I := I) g α
        hf0_proj t ht]
  exact geodesicVectorFieldChartFiber_eq_chartPhaseVF (I := I) g α
    hf0_proj t ht

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma achart_modelProd_ft₀_eq
    {f : ℝ → TangentBundle I M} {α : M} {t₀ : ℝ}
    (hft₀_proj : (f t₀).proj = α) :
    achart (ModelProd H E) (f t₀) =
      achart (ModelProd H E) (⟨α, (0 : E)⟩ : TangentBundle I M) := by
  apply achart_modelProd_eq_of_proj_eq (I := I)
  exact hft₀_proj

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tangentCoordChange_tangent_ft₀_eq
    {f : ℝ → TangentBundle I M} {α : M} {t₀ : ℝ}
    (hft₀_proj : (f t₀).proj = α) (q : TangentBundle I M) :
    tangentCoordChange I.tangent q (f t₀) q =
      tangentCoordChange I.tangent q (⟨α, (0 : E)⟩ : TangentBundle I M) q := by
  change (tangentBundleCore I.tangent (TangentBundle I M)).coordChange
      (achart (ModelProd H E) q) (achart (ModelProd H E) (f t₀)) q =
    (tangentBundleCore I.tangent (TangentBundle I M)).coordChange
      (achart (ModelProd H E) q)
      (achart (ModelProd H E) (⟨α, (0 : E)⟩ : TangentBundle I M)) q
  rw [achart_modelProd_ft₀_eq (I := I) (f := f) (α := α) (t₀ := t₀) hft₀_proj]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartPushVF_eq_geodesicVectorFieldChartFiber_at
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : ℝ → TangentBundle I M} {t₀ : ℝ} (hft₀_proj : (f t₀).proj = α)
    (s : ℝ) (hs : (f s).proj ∈ (chartAt H α).source) :
    chartPushVF (I := I) g α f t₀ s =
      geodesicVectorFieldChartFiber (I := I) g α (f s) := by
  unfold chartPushVF
  rw [tangentCoordChange_tangent_ft₀_eq (I := I) (t₀ := t₀) hft₀_proj (f s)]
  exact tangentCoordChange_tangent_geodesicVF (I := I) g α (f s) hs

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem geodesicVectorFieldChartFiber_eq_chartPhaseVF_at
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : ℝ → TangentBundle I M} {t₀ : ℝ} (hft₀_proj : (f t₀).proj = α)
    (s : ℝ) (hs : (f s).proj ∈ (chartAt H α).source) :
    geodesicVectorFieldChartFiber (I := I) g α (f s) =
      chartPhaseVF (I := I) g α (chartPushLift (I := I) f t₀ s) := by
  classical
  have hpair : chartPushLift (I := I) f t₀ s =
      (extChartAt I α (f s).proj, chartFiberCoord (I := I) α (f s)) := by
    have h_eq := chartPushLift_eq_pair (I := I) (f := f) (t₀ := t₀) (t := s) ?_
    · rw [h_eq]
      rw [hft₀_proj]
    · rw [hft₀_proj]; exact hs
  rw [hpair]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartPushVF_eq_chartPhaseVF_at
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : ℝ → TangentBundle I M} {t₀ : ℝ} (hft₀_proj : (f t₀).proj = α)
    (s : ℝ) (hs : (f s).proj ∈ (chartAt H α).source) :
    chartPushVF (I := I) g α f t₀ s =
      chartPhaseVF (I := I) g α (chartPushLift (I := I) f t₀ s) := by
  rw [chartPushVF_eq_geodesicVectorFieldChartFiber_at (I := I) g α
        hft₀_proj s hs]
  exact geodesicVectorFieldChartFiber_eq_chartPhaseVF_at (I := I) g α
    hft₀_proj s hs

end ChartPushVFEq

section EventualChartPhase

variable [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartPushLift_eventually_hasDerivAt_chartPhaseVF
    {g : SmoothRiemannianMetric I M} {α : M}
    {f : ℝ → TangentBundle I M}
    (hf0_proj : (f 0).proj = α)
    (hf : IsMIntegralCurveAt f (geodesicVectorFieldChart (I := I) g α) 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (chartPushLift (I := I) f 0)
        (chartPhaseVF (I := I) g α (chartPushLift (I := I) f 0 t)) t := by
  have hd := chartPushLift_eventually_hasDerivAt (I := I) (g := g) (α := α)
    (t₀ := 0) (f := f) hf
  have hπ_cont : Continuous
      (Bundle.TotalSpace.proj : TangentBundle I M → M) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hf_cont0 : ContinuousAt f 0 := hf.continuousAt
  have hcomp0 : ContinuousAt (fun t => (f t).proj) 0 :=
    hπ_cont.continuousAt.comp hf_cont0
  have hα_open : IsOpen (chartAt H α).source := (chartAt H α).open_source
  have hα_mem : α ∈ (chartAt H α).source := mem_chart_source H α
  have hf0_α : (f 0).proj = α := hf0_proj
  have hα_nhds : (chartAt H α).source ∈ 𝓝 α := hα_open.mem_nhds hα_mem
  have hsrc_nhds : (fun t => (f t).proj) ⁻¹' (chartAt H α).source ∈ 𝓝 (0 : ℝ) := by
    apply hcomp0.preimage_mem_nhds
    rw [hf0_α]
    exact hα_nhds
  filter_upwards [hd, hsrc_nhds] with t htD ht_source
  have hreplace : chartPushVF (I := I) g α f 0 t =
      chartPhaseVF (I := I) g α (chartPushLift (I := I) f 0 t) :=
    chartPushVF_eq_chartPhaseVF (I := I) g α hf0_proj t ht_source
  rw [hreplace] at htD
  exact htD

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushLift_eventually_hasDerivAt_chartPhaseVF_and_target_interior
    {g : SmoothRiemannianMetric I M} {α : M}
    {f : ℝ → TangentBundle I M}
    (hf0_proj : (f 0).proj = α)
    (hf : IsMIntegralCurveAt f (geodesicVectorFieldChart (I := I) g α) 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (chartPushLift (I := I) f 0)
        (chartPhaseVF (I := I) g α (chartPushLift (I := I) f 0 t)) t ∧
      chartPushLift (I := I) f 0 t ∈
        (interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) := by
  have hπ_cont : Continuous
      (Bundle.TotalSpace.proj : TangentBundle I M → M) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hf_cont0 : ContinuousAt f 0 := hf.continuousAt
  have hcomp0 : ContinuousAt (fun t => (f t).proj) 0 :=
    hπ_cont.continuousAt.comp hf_cont0
  have hα_open : IsOpen (chartAt H α).source := (chartAt H α).open_source
  have hα_mem : α ∈ (chartAt H α).source := mem_chart_source H α
  have hf0_α : (f 0).proj = α := hf0_proj
  have hα_nhds : (chartAt H α).source ∈ 𝓝 α := hα_open.mem_nhds hα_mem
  have hsrc_nhds : (fun t => (f t).proj) ⁻¹' (chartAt H α).source ∈ 𝓝 (0 : ℝ) := by
    apply hcomp0.preimage_mem_nhds
    rw [hf0_α]
    exact hα_nhds
  have hd_phase :=
    chartPushLift_eventually_hasDerivAt_chartPhaseVF (I := I) (g := g) (α := α)
      (f := f) hf0_proj hf
  filter_upwards [hd_phase, hsrc_nhds] with t htD ht_source
  refine ⟨htD, ?_⟩
  have hpair : chartPushLift (I := I) f 0 t =
      (extChartAt I α (f t).proj, chartFiberCoord (I := I) α (f t)) := by
    have h_eq := chartPushLift_eq_pair (I := I) (f := f) (t₀ := 0) (t := t) ?_
    · rw [h_eq]; rw [hf0_α]
    · rw [hf0_α]; exact ht_source
  rw [hpair]
  refine ⟨?_, Set.mem_univ _⟩
  have h_target : extChartAt I α (f t).proj ∈ (extChartAt I α).target := by
    have h_source : (f t).proj ∈ (extChartAt I α).source := by
      rw [extChartAt_source]
      exact ht_source
    exact (extChartAt I α).map_source h_source
  exact extChartAt_target_subset_interior_of_boundaryless (I := I) α h_target

end EventualChartPhase

section Bridge

variable [I.Boundaryless] [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_chartFlowGeodesicCurve_eventually_eq
    (g : SmoothRiemannianMetric I M) (p : M) (v_chart : E)
    {γ : ℝ → M}
    {f : ℝ → TangentBundle I M}
    (hproj : ∀ t, (f t).proj = γ t)
    (hf0 : f 0 = (⟨p, v_chart⟩ : TangentBundle I M))
    (hf_int_at0 : IsMIntegralCurveAt f
      (geodesicVectorFieldChart (I := I) g p) 0) :
    ∃ (Φ : (E × E) × ℝ → E × E),
      Φ (((extChartAt I p p, v_chart) : E × E), 0) =
        (extChartAt I p p, v_chart) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        γ t = chartFlowGeodesicCurve (I := I) Φ p v_chart t) := by
  have hf0_proj : (f 0).proj = p := by rw [hf0]
  have hd := chartPushLift_eventually_hasDerivAt_chartPhaseVF_and_target_interior
    (I := I) (g := g) (α := p) (f := f) hf0_proj hf_int_at0
  exact exists_chartFlowGeodesicCurve_eventually_eq_of_chart_phase
    (I := I) (g := g) (p := p) (v_chart := v_chart)
    (γ := γ) (f := f) hproj hf0 hf_int_at0 hd

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedFlow_eq_maximalGeodesicChosenCurve_eventually
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    {t₁ : ℝ} (ht₁ : t₁ ∈ maximalGeodesicInterval (I := I) g p v)
    {f : ℝ → TangentBundle I M}
    (hproj_chosen : ∀ t, (f t).proj =
      maximalGeodesicChosenCurve (I := I) g p v ht₁ t)
    (hf0 : f 0 = (⟨p, v⟩ : TangentBundle I M))
    (hf_int_at0 : IsMIntegralCurveAt f
      (geodesicVectorFieldChart (I := I) g p) 0) :
    ∃ (Φ : (E × E) × ℝ → E × E),
      Φ (((extChartAt I p p, (v : E)) : E × E), 0) =
        (extChartAt I p p, (v : E)) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        maximalGeodesicChosenCurve (I := I) g p v ht₁ t =
          chartFlowGeodesicCurve (I := I) Φ p (v : E) t) :=
  exists_chartFlowGeodesicCurve_eventually_eq
    (I := I) (g := g) (p := p) (v_chart := (v : E))
    (γ := maximalGeodesicChosenCurve (I := I) g p v ht₁)
    (f := f) hproj_chosen hf0 hf_int_at0

end Bridge

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/ChartFlow/Coordinates/VectorField.lean ======
