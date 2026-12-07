-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/NativeFlow.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.FieldCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.FlowRegularity

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.NativeFlow
section

open Set Function Filter Topology Manifold
open scoped ContDiff
variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow.field_eq_zero_of_notMem_support, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFlow.lean:26-29, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted to manifold vector fields from the accepted same-tree module
--     hs_punctured_surface_peripheral_presentation/CompactFlow.lean (o042),
--     whose construction adapts pinned LeanPool.HopfProblem/Recognition/Smale1.lean.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow | open Set Function Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]
theorem field_eq_zero_of_notMem_support {v : (x : M) → TangentSpace (𝓘(ℝ, F)) x}
    {x : M} (hx : x ∉ closure {y | v y ≠ 0}) : v x = 0 := by
  by_contra h
  exact hx (subset_closure h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow.exists_uniformIntegralCurves, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFlow.lean:31-60, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted to manifold vector fields from the accepted same-tree module
--     hs_punctured_surface_peripheral_presentation/CompactFlow.lean (o042),
--     whose construction adapts pinned LeanPool.HopfProblem/Recognition/Smale1.lean.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow | open Set Function Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]
/-- A compactly supported vector field admits integral curves for a uniform
positive time at every starting point. The finite-cover step adapts the compact
manifold argument in `LeanPool.HopfProblem.Recognition.Smale1`; points outside the
support use constant curves. -/
theorem exists_uniformIntegralCurves {v : (x : M) → TangentSpace (𝓘(ℝ, F)) x} (hv : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) 1
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓘(ℝ, F)) M)))
    (hvc : IsCompact (closure {x | v x ≠ 0})) :
    ∃ ε > (0 : ℝ), ∀ x : M, ∃ γ : ℝ → M,
      γ 0 = x ∧ IsMIntegralCurveOn γ v (Ioo (-ε) ε) := by
  classical
  choose U hU hp ε hε F hFc hF using fun p : M =>
    Smale.FlowConstruction.exists_manifoldLocalFlow p (hv p)
  obtain ⟨s, hs⟩ := hvc.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hp x⟩)
  have hN : (⋂ p ∈ s, Ioo (-(ε p)) (ε p)) ∈ 𝓝 (0 : ℝ) :=
    (Filter.biInter_finset_mem s).mpr fun p _ =>
      Ioo_mem_nhds (neg_lt_zero.mpr (hε p)) (hε p)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨δ, hδ, fun x => ?_⟩
  by_cases hx : x ∈ closure {x | v x ≠ 0}
  · obtain ⟨p, hps, hxU⟩ := mem_iUnion₂.mp (hs hx)
    refine ⟨fun t => F p (x, t), (hF p x hxU).1, (hF p x hxU).2.mono ?_⟩
    intro t ht
    apply mem_iInter₂.mp (hδsub ?_) p hps
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using abs_lt.mpr ht
  · refine ⟨fun _ => x, rfl, ?_⟩
    intro t ht
    have hz : v x = 0 := field_eq_zero_of_notMem_support hx
    simp only [hz, ContinuousLinearMap.smulRight_zero]
    exact hasMFDerivWithinAt_const _ _ _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow.exists_globalIntegralCurve, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFlow.lean:62-67, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted to manifold vector fields from the accepted same-tree module
--     hs_punctured_surface_peripheral_presentation/CompactFlow.lean (o042),
--     whose construction adapts pinned LeanPool.HopfProblem/Recognition/Smale1.lean.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow | open Set Function Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]
theorem exists_globalIntegralCurve {v : (x : M) → TangentSpace (𝓘(ℝ, F)) x} (hv : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) 1
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓘(ℝ, F)) M)))
    (hvc : IsCompact (closure {x | v x ≠ 0})) (x : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v := by
  obtain ⟨ε, hε, h⟩ := exists_uniformIntegralCurves hv hvc
  exact exists_isMIntegralCurve_of_isMIntegralCurveOn hv hε h x

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow.flow, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFlow.lean:69-71, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted to manifold vector fields from the accepted same-tree module
--     hs_punctured_surface_peripheral_presentation/CompactFlow.lean (o042),
--     whose construction adapts pinned LeanPool.HopfProblem/Recognition/Smale1.lean.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow | open Set Function Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]
def flow {v : (x : M) → TangentSpace (𝓘(ℝ, F)) x} (hv : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) 1
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓘(ℝ, F)) M))) (hvc : IsCompact (closure {x | v x ≠ 0}))
    (t : ℝ) (x : M) : M := (exists_globalIntegralCurve hv hvc x).choose t

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow.flow_zero, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFlow.lean:73-75, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted to manifold vector fields from the accepted same-tree module
--     hs_punctured_surface_peripheral_presentation/CompactFlow.lean (o042),
--     whose construction adapts pinned LeanPool.HopfProblem/Recognition/Smale1.lean.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow | open Set Function Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]
theorem flow_zero {v : (x : M) → TangentSpace (𝓘(ℝ, F)) x} (hv : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) 1
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓘(ℝ, F)) M))) (hvc : IsCompact (closure {x | v x ≠ 0})) (x : M) :
    flow hv hvc 0 x = x := (exists_globalIntegralCurve hv hvc x).choose_spec.1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow.isMIntegralCurve_flow, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFlow.lean:77-81, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted to manifold vector fields from the accepted same-tree module
--     hs_punctured_surface_peripheral_presentation/CompactFlow.lean (o042),
--     whose construction adapts pinned LeanPool.HopfProblem/Recognition/Smale1.lean.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow | open Set Function Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]
theorem isMIntegralCurve_flow {v : (x : M) → TangentSpace (𝓘(ℝ, F)) x} (hv : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) 1
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓘(ℝ, F)) M)))
    (hvc : IsCompact (closure {x | v x ≠ 0})) (x : M) :
    IsMIntegralCurve (fun t => flow hv hvc t x) v :=
  (exists_globalIntegralCurve hv hvc x).choose_spec.2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow.flow_add, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFlow.lean:83-91, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted to manifold vector fields from the accepted same-tree module
--     hs_punctured_surface_peripheral_presentation/CompactFlow.lean (o042),
--     whose construction adapts pinned LeanPool.HopfProblem/Recognition/Smale1.lean.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow | open Set Function Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]
theorem flow_add {v : (x : M) → TangentSpace (𝓘(ℝ, F)) x} (hv : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) 1
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓘(ℝ, F)) M))) (hvc : IsCompact (closure {x | v x ≠ 0}))
    (s t : ℝ) (x : M) : flow hv hvc (s + t) x = flow hv hvc s (flow hv hvc t x) := by
  have h₁ := (isMIntegralCurve_flow hv hvc x).comp_add t
  have h₂ := isMIntegralCurve_flow hv hvc (flow hv hvc t x)
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    hv h₁ h₂ (t₀ := 0)
    (by simp only [Function.comp_apply, zero_add, flow_zero])
  exact congrFun heq s

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow.flow_fixed_of_zero, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFlow.lean:93-103, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted to manifold vector fields from the accepted same-tree module
--     hs_punctured_surface_peripheral_presentation/CompactFlow.lean (o042),
--     whose construction adapts pinned LeanPool.HopfProblem/Recognition/Smale1.lean.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow | open Set Function Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]
theorem flow_fixed_of_zero {v : (x : M) → TangentSpace (𝓘(ℝ, F)) x} (hv : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) 1
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓘(ℝ, F)) M))) (hvc : IsCompact (closure {x | v x ≠ 0}))
    {x : M} (hx : v x = 0) (t : ℝ) : flow hv hvc t x = x := by
  have hc : IsMIntegralCurve (fun _ : ℝ => x) v := by
    intro s
    simp only [hx, ContinuousLinearMap.smulRight_zero]
    exact hasMFDerivAt_const _ _
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    hv (isMIntegralCurve_flow hv hvc x) hc
    (t₀ := 0) (flow_zero hv hvc x)
  exact congrFun heq t

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow.flow_eq_local, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFlow.lean:109-119, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted to manifold vector fields from the accepted same-tree module
--     hs_punctured_surface_peripheral_presentation/CompactFlow.lean (o042),
--     whose construction adapts pinned LeanPool.HopfProblem/Recognition/Smale1.lean.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow | open Set Function Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]
/- The continuity argument below adapts the corresponding compact-manifold
flow arguments in `LeanPool.HopfProblem.Recognition.Smale1`. Compactness is needed
only on the support: the flow is the identity off it. -/
theorem flow_eq_local {v : (x : M) → TangentSpace (𝓘(ℝ, F)) x} (hv : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) 1
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓘(ℝ, F)) M))) (hvc : IsCompact (closure {x | v x ≠ 0}))
    {U : Set M} {ε : ℝ} (hε : 0 < ε) {F : M × ℝ → M}
    (hF : ∀ x ∈ U, F (x, 0) = x ∧
      IsMIntegralCurveOn (fun t => F (x, t)) v (Ioo (-ε) ε))
    {x : M} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    flow hv hvc t x = F (x, t) :=
  isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
    ⟨neg_lt_zero.mpr hε, hε⟩ hv
    ((isMIntegralCurve_flow hv hvc x).isMIntegralCurveOn _) (hF x hx).2
    ((flow_zero hv hvc x).trans (hF x hx).1.symm) ht

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow.exists_continuousOn_flow, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFlow.lean:121-131, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted to manifold vector fields from the accepted same-tree module
--     hs_punctured_surface_peripheral_presentation/CompactFlow.lean (o042),
--     whose construction adapts pinned LeanPool.HopfProblem/Recognition/Smale1.lean.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow | open Set Function Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]
theorem exists_continuousOn_flow {v : (x : M) → TangentSpace (𝓘(ℝ, F)) x} (hv : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) 1
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓘(ℝ, F)) M)))
    (hvc : IsCompact (closure {x | v x ≠ 0})) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ ε > (0 : ℝ),
      ContinuousOn (Function.uncurry (flow hv hvc)) (Ioo (-ε) ε ×ˢ U) := by
  obtain ⟨U, hU, hp, ε, hε, F, hFc, hF⟩ :=
    Smale.FlowConstruction.exists_manifoldLocalFlow p (hv p)
  refine ⟨U, hU, hp, ε, hε, ?_⟩
  have hc : ContinuousOn (fun q : ℝ × M => F (q.2, q.1)) (Ioo (-ε) ε ×ˢ U) :=
    hFc.comp continuous_swap.continuousOn (fun _ hq => ⟨hq.2, hq.1⟩)
  exact hc.congr (fun q hq => flow_eq_local hv hvc hε hF hq.2 hq.1)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow.exists_smalltime_continuous, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFlow.lean:133-159, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted to manifold vector fields from the accepted same-tree module
--     hs_punctured_surface_peripheral_presentation/CompactFlow.lean (o042),
--     whose construction adapts pinned LeanPool.HopfProblem/Recognition/Smale1.lean.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow | open Set Function Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]
theorem exists_smalltime_continuous {v : (x : M) → TangentSpace (𝓘(ℝ, F)) x} (hv : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) 1
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓘(ℝ, F)) M)))
    (hvc : IsCompact (closure {x | v x ≠ 0})) :
    ∃ ε > (0 : ℝ), ∀ t ∈ Ioo (-ε) ε, Continuous (flow hv hvc t) := by
  classical
  choose U hU hp ε hε hF using exists_continuousOn_flow hv hvc
  obtain ⟨s, hs⟩ := hvc.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hp x⟩)
  have hN : (⋂ p ∈ s, Ioo (-(ε p)) (ε p)) ∈ 𝓝 (0 : ℝ) :=
    (Filter.biInter_finset_mem s).mpr fun p _ =>
      Ioo_mem_nhds (neg_lt_zero.mpr (hε p)) (hε p)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨δ, hδ, ?_⟩
  intro t ht
  have htall : t ∈ ⋂ p ∈ s, Ioo (-(ε p)) (ε p) :=
    hδsub (by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using abs_lt.mpr ht)
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ closure {x | v x ≠ 0}
  · obtain ⟨p, hps, hxp⟩ := mem_iUnion₂.mp (hs hx)
    have htp := mem_iInter₂.mp htall p hps
    exact ((hF p).continuousAt (prod_mem_nhds
      (Ioo_mem_nhds htp.1 htp.2) ((hU p).mem_nhds hxp))).comp
        (continuousAt_const.prodMk continuousAt_id)
  · apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [(isClosed_closure).isOpen_compl.mem_nhds hx] with y hy
    exact flow_fixed_of_zero hv hvc (field_eq_zero_of_notMem_support hy) t

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow.continuous_flow_time, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFlow.lean:161-190, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted to manifold vector fields from the accepted same-tree module
--     hs_punctured_surface_peripheral_presentation/CompactFlow.lean (o042),
--     whose construction adapts pinned LeanPool.HopfProblem/Recognition/Smale1.lean.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow | open Set Function Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]
theorem continuous_flow_time {v : (x : M) → TangentSpace (𝓘(ℝ, F)) x} (hv : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) 1
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓘(ℝ, F)) M)))
    (hvc : IsCompact (closure {x | v x ≠ 0})) (t : ℝ) : Continuous (flow hv hvc t) := by
  obtain ⟨ε, hε, hsmall⟩ := exists_smalltime_continuous hv hvc
  let S : Set ℝ := {s | Continuous (flow hv hvc s)}
  have hstep {s u : ℝ} (hs : s ∈ S) (hu : dist u s < ε) : u ∈ S := by
    have hus : u - s ∈ Ioo (-ε) ε := by
      exact abs_lt.mp (by simpa only [Real.dist_eq] using hu)
    have hc := (hsmall (u - s) hus).comp hs
    have heq : (fun x => flow hv hvc (u - s) (flow hv hvc s x)) = flow hv hvc u := by
      funext x
      rw [← flow_add, sub_add_cancel]
    change Continuous (flow hv hvc u)
    rw [← heq]
    exact hc
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr fun s hs =>
    Filter.mem_of_superset (Metric.ball_mem_nhds s hε) (fun u hu => hstep hs hu)
  have hSc : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr fun s hs =>
    Filter.mem_of_superset (Metric.ball_mem_nhds s hε)
      (fun u hu h => hs (hstep h (by change dist u s < ε at hu; rwa [dist_comm])))
  have hzero : (0 : ℝ) ∈ S := by
    change Continuous (flow hv hvc 0)
    have heq : flow hv hvc 0 = id := funext (flow_zero hv hvc)
    rw [heq]
    exact continuous_id
  have hSuniv : S = univ :=
    (show IsClopen S from ⟨isOpen_compl_iff.mp hSc, hS⟩).eq_univ ⟨0, hzero⟩
  change t ∈ S
  rw [hSuniv]
  exact mem_univ t

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow.continuous_flow, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFlow.lean:192-213, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted to manifold vector fields from the accepted same-tree module
--     hs_punctured_surface_peripheral_presentation/CompactFlow.lean (o042),
--     whose construction adapts pinned LeanPool.HopfProblem/Recognition/Smale1.lean.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow | open Set Function Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]
theorem continuous_flow {v : (x : M) → TangentSpace (𝓘(ℝ, F)) x} (hv : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) 1
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓘(ℝ, F)) M))) (hvc : IsCompact (closure {x | v x ≠ 0})) :
    Continuous (Function.uncurry (flow hv hvc)) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨U, hU, hp, ε, hε, hF⟩ := exists_continuousOn_flow hv hvc (flow hv hvc q.1 q.2)
  have hzero := hF.continuousAt
    (prod_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε) (hU.mem_nhds hp))
  have hmap : ContinuousAt (fun r : ℝ × M => (r.1 - q.1, flow hv hvc q.1 r.2)) q :=
    (continuousAt_fst.sub continuousAt_const).prodMk
      ((continuous_flow_time hv hvc q.1).continuousAt.comp continuousAt_snd)
  have hzero' : ContinuousAt (Function.uncurry (flow hv hvc))
      ((fun r : ℝ × M => (r.1 - q.1, flow hv hvc q.1 r.2)) q) := by
    simpa only [sub_self] using hzero
  have hcomp := hzero'.comp (f := fun r : ℝ × M =>
    (r.1 - q.1, flow hv hvc q.1 r.2)) hmap
  have heq : (fun r : ℝ × M => flow hv hvc (r.1 - q.1) (flow hv hvc q.1 r.2)) =
      Function.uncurry (flow hv hvc) := by
    funext r
    rw [← flow_add, sub_add_cancel]
    rfl
  exact heq ▸ hcomp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow.toFlow, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFlow.lean:215-223, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted to manifold vector fields from the accepted same-tree module
--     hs_punctured_surface_peripheral_presentation/CompactFlow.lean (o042),
--     whose construction adapts pinned LeanPool.HopfProblem/Recognition/Smale1.lean.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow | open Set Function Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]
/-- The complete continuous flow of a compactly supported continuously
 differentiable vector field on a Hausdorff manifold. -/
def toFlow {v : (x : M) → TangentSpace (𝓘(ℝ, F)) x} (hv : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) 1
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓘(ℝ, F)) M))) (hvc : IsCompact (closure {x | v x ≠ 0})) :
    Flow ℝ M where
  toFun := flow hv hvc
  cont' := continuous_flow hv hvc
  map_add' := flow_add hv hvc
  map_zero' := flow_zero hv hvc

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow.isMIntegralCurve_toFlow, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFlow.lean:225-229, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted to manifold vector fields from the accepted same-tree module
--     hs_punctured_surface_peripheral_presentation/CompactFlow.lean (o042),
--     whose construction adapts pinned LeanPool.HopfProblem/Recognition/Smale1.lean.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow | open Set Function Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]
theorem isMIntegralCurve_toFlow {v : (x : M) → TangentSpace (𝓘(ℝ, F)) x} (hv : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) 1
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓘(ℝ, F)) M)))
    (hvc : IsCompact (closure {x | v x ≠ 0})) (x : M) :
    IsMIntegralCurve (fun t => toFlow hv hvc t x) v :=
  isMIntegralCurve_flow hv hvc x

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow.exists_uniform_smalltime_contMDiff, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFlow.lean:232-265, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted to manifold vector fields from the accepted same-tree module
--     hs_punctured_surface_peripheral_presentation/CompactFlow.lean (o042),
--     whose construction adapts pinned LeanPool.HopfProblem/Recognition/Smale1.lean.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow | open Set Function Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]
/-- Smoothness near time zero, uniformly on a compact support, gives a uniform
interval of smooth time maps. The proof adapts the compact-manifold argument
in `LeanPool.HopfProblem`, `Recognition/Smale4.lean`. -/
theorem exists_uniform_smalltime_contMDiff (G : Flow ℝ M) (n : ℕ)
    {K : Set M} (hK : IsCompact K) (hfixed : ∀ t x, x ∉ K → G t x = x)
    (hzero : ∀ p : M, ContMDiffAt ((𝓘(ℝ, F)).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, F)) n
      (fun q : M × ℝ => G q.2 q.1) (p, 0)) :
    ∃ ε > (0 : ℝ), ∀ t ∈ Ioo (-ε) ε, ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F)) n (G t) := by
  let U : Set (M × ℝ) :=
    {q | ContMDiffAt ((𝓘(ℝ, F)).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, F)) n
      (fun r : M × ℝ => G r.2 r.1) q}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    exact (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hq
  let T : Set ℝ := {t | ∀ p ∈ K, (t, p) ∈ Prod.swap ⁻¹' U}
  have hT : IsOpen T :=
    Smale.MorsePerturbation.isOpen_forall_mem_compact hK (hU.preimage continuous_swap)
  have h0 : (0 : ℝ) ∈ T := fun p _ => hzero p
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds h0)
  refine ⟨ε, hε, ?_⟩
  intro t ht p
  by_cases hp : p ∈ K
  · have htT : t ∈ T := hεsub (by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using abs_lt.mpr ht)
    have hj : ContMDiffAt ((𝓘(ℝ, F)).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, F)) n
        (fun q : M × ℝ => G q.2 q.1) (p, t) := htT p hp
    have hι : ContMDiffAt (𝓘(ℝ, F)) ((𝓘(ℝ, F)).prod (𝓘(ℝ, ℝ))) n
        (fun x : M => (x, t)) p := contMDiffAt_id.prodMk contMDiffAt_const
    have hh := hj.comp p hι
    exact hh
  · apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hp] with y hy
    exact hfixed t y hy

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow.contMDiff_time_of_compact_support, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFlow.lean:267-297, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted to manifold vector fields from the accepted same-tree module
--     hs_punctured_surface_peripheral_presentation/CompactFlow.lean (o042),
--     whose construction adapts pinned LeanPool.HopfProblem/Recognition/Smale1.lean.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow | open Set Function Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]
/-- Propagate smoothness along time using the flow identity. -/
theorem contMDiff_time_of_compact_support (G : Flow ℝ M) (n : ℕ)
    {K : Set M} (hK : IsCompact K) (hfixed : ∀ t x, x ∉ K → G t x = x)
    (hzero : ∀ p : M, ContMDiffAt ((𝓘(ℝ, F)).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, F)) n
      (fun q : M × ℝ => G q.2 q.1) (p, 0)) (t : ℝ) :
    ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F)) n (G t) := by
  obtain ⟨ε, hε, hsmall⟩ := exists_uniform_smalltime_contMDiff G n hK hfixed hzero
  let S : Set ℝ := {s | ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F)) n (G s)}
  have hstep {s u : ℝ} (hs : s ∈ S) (hu : dist u s < ε) : u ∈ S := by
    have hus : u - s ∈ Ioo (-ε) ε := abs_lt.mp (by simpa only [Real.dist_eq] using hu)
    have hc := (hsmall (u - s) hus).comp hs
    have heq : (fun x => G (u - s) (G s x)) = G u := by
      funext x
      rw [← G.map_add, sub_add_cancel]
    change ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F)) n (G u)
    rw [← heq]
    exact hc
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr fun s hs =>
    Filter.mem_of_superset (Metric.ball_mem_nhds s hε) (fun u hu => hstep hs hu)
  have hSc : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr fun s hs =>
    Filter.mem_of_superset (Metric.ball_mem_nhds s hε)
      (fun u hu h => hs (hstep h (by change dist u s < ε at hu; rwa [dist_comm])))
  have h0 : (0 : ℝ) ∈ S := by
    have heq : G 0 = id := funext G.map_zero_apply
    change ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F)) n (G 0)
    rw [heq]
    exact contMDiff_id
  have hSuniv : S = univ :=
    (show IsClopen S from ⟨isOpen_compl_iff.mp hSc, hS⟩).eq_univ ⟨0, h0⟩
  have ht : t ∈ S := by rw [hSuniv]; exact mem_univ t
  exact ht

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow.contMDiff_toFlow, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeFlow.lean:299-329, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted to manifold vector fields from the accepted same-tree module
--     hs_punctured_surface_peripheral_presentation/CompactFlow.lean (o042),
--     whose construction adapts pinned LeanPool.HopfProblem/Recognition/Smale1.lean.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeFlow | open Set Function Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]
/-- The complete flow of a compactly supported smooth manifold field is smooth
jointly in its starting point and time. -/
theorem contMDiff_toFlow [FiniteDimensional ℝ F]
    {v : (x : M) → TangentSpace (𝓘(ℝ, F)) x}
    (hv : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓘(ℝ, F)) M)))
    (hvc : IsCompact (closure {x | v x ≠ 0})) :
    ContMDiff ((𝓘(ℝ, F)).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, F)) ∞
      (fun q : M × ℝ => toFlow (hv.of_le (by simp)) hvc q.2 q.1) := by
  let G := toFlow (hv.of_le (by simp)) hvc
  have hzero := Degree.SmoothODE.contMDiffAt_native_flow_zero hv G
    (isMIntegralCurve_toFlow (hv.of_le (by simp)) hvc)
  have hfixed (t : ℝ) (x : M) (hx : x ∉ closure {x | v x ≠ 0}) : G t x = x :=
    flow_fixed_of_zero (hv.of_le (by simp)) hvc (field_eq_zero_of_notMem_support hx) t
  apply contMDiff_infty.mpr
  intro n q
  have h0 (p : M) := contMDiffAt_infty.mp (hzero p) n
  have hmap : ContMDiffAt ((𝓘(ℝ, F)).prod (𝓘(ℝ, ℝ)))
      ((𝓘(ℝ, F)).prod (𝓘(ℝ, ℝ))) n
      (fun r : M × ℝ => (G q.2 r.1, r.2 - q.2)) q :=
    ((contMDiff_time_of_compact_support G n hvc hfixed h0 q.2).contMDiffAt.comp q
      contMDiffAt_fst).prodMk (contMDiffAt_snd.sub contMDiffAt_const)
  have hG : ContMDiffAt ((𝓘(ℝ, F)).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, F)) n
      (fun r : M × ℝ => G r.2 r.1) (G q.2 q.1, q.2 - q.2) := by
    simpa only [sub_self] using h0 (G q.2 q.1)
  have hcomp := hG.comp q hmap
  have heq : (fun r : M × ℝ => G (r.2 - q.2) (G q.2 r.1)) =
      (fun r : M × ℝ => G r.2 r.1) := by
    funext r
    rw [← G.map_add, sub_add_cancel]
  simpa only [Function.comp_def, sub_self, heq] using hcomp

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.NativeFlow
