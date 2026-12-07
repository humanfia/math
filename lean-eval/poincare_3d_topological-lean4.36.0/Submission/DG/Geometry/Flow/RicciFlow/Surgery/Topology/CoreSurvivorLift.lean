-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/Descendants.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CollapseCoreFiber.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CoreSurvivorLift.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Connected.Clopen
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ChildParent
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.Comparison

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/Descendants.lean ======
section


noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
namespace DescendantInterior

private theorem connected_of_dense_local_inter {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {U : Set X} (hU : Dense U) (hne : U.Nonempty)
    (hloc : ∀ p : X, ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ IsPreconnected (V ∩ U)) :
    IsConnected U := by
  obtain ⟨x, hx⟩ := hne
  let C := connectedComponentIn U x
  have hCU : C ⊆ U := connectedComponentIn_subset U x
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCo : IsOpen (closure C) := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨V, hVo, hyV, hVU⟩ := hloc y
    obtain ⟨z, hzV, hzC⟩ := mem_closure_iff.mp hy V hVo hyV
    have hVC : V ∩ U ⊆ C := by
      have hz : V ∩ U ⊆ connectedComponentIn U z :=
        hVU.subset_connectedComponentIn ⟨hzV, hCU hzC⟩ inter_subset_right
      rwa [← connectedComponentIn_eq hzC] at hz
    exact mem_of_superset (hVo.mem_nhds hyV)
      ((hU.open_subset_closure_inter hVo).trans (closure_mono hVC))
  have hCall : closure C = univ :=
    (show IsClopen (closure C) from ⟨isClosed_closure, hCo⟩).eq_univ
      ⟨x, subset_closure hxC⟩
  have hclosed : IsClosed ((Subtype.val : U → X) ⁻¹' C) := by
    simp only [C, connectedComponentIn_eq_image hx,
      Set.preimage_image_eq _ Subtype.val_injective]
    exact isClosed_connectedComponent
  have hUC : U ⊆ C := by
    have hh := isClosed_preimage_val.mp hclosed
    simpa only [inter_eq_right.mpr hCU, hCall, inter_univ] using hh
  refine ⟨⟨x, hx⟩, ?_⟩
  rw [← subset_antisymm hCU hUC]
  exact isPreconnected_connectedComponentIn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem chart_inverse_interior (p : M) {v : E}
    (hv : v ∈ interior (extChartAt I p).target) :
    (extChartAt I p).symm v ∈ I.interior M := by
  have hvt : v ∈ (extChartAt I p).target := interior_subset hv
  have hy : (extChartAt I p).symm v ∈ (chartAt H p).source := by
    simpa only [extChartAt_source] using (extChartAt I p).map_target hvt
  apply (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H p) hy).mpr
  change (extChartAt I p) ((extChartAt I p).symm v) ∈ interior (extChartAt I p).target
  simpa only [(extChartAt I p).right_inv hvt] using hv

private theorem dense_interior : Dense (I.interior M) := by
  intro p
  have hc : extChartAt I p p ∈ closure (interior (extChartAt I p).target) :=
    extChartAt_target_subset_closure_interior (mem_extChartAt_target (I := I) p)
  have him := mem_closure_image
    ((chartAt H p).continuousAt_extend_symm (I := I) (mem_chart_source H p)) hc
  have hsub : (extChartAt I p).symm '' interior (extChartAt I p).target ⊆ I.interior M := by
    rintro _ ⟨v, hv, rfl⟩
    exact chart_inverse_interior I p hv
  have hh := closure_mono hsub him
  change (extChartAt I p).symm (extChartAt I p p) ∈ closure (I.interior M) at hh
  rw [(extChartAt I p).left_inv (mem_extChartAt_source p)] at hh
  exact hh

private theorem locally_preconnected_inter_interior (p : M) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ IsPreconnected (V ∩ I.interior M) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (extChartAt_target_union_compl_range_mem_nhds_of_mem (mem_extChartAt_target (I := I) p))
  have hsub : Metric.ball (extChartAt I p p) r ∩ range I ⊆ (extChartAt I p).target := by
    intro v hv
    rcases hball hv.1 with h | h
    · exact h
    · exact False.elim (h hv.2)
  let V : Set M := (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' Metric.ball (extChartAt I p p) r
  have hVo : IsOpen V := (chartAt H p).isOpen_extend_preimage' Metric.isOpen_ball
  have hpV : p ∈ V := ⟨mem_extChartAt_source p, Set.mem_preimage.mpr (Metric.mem_ball_self hr)⟩
  refine ⟨V, hVo, hpV, ?_⟩
  have he : V ∩ I.interior M =
      (extChartAt I p).symm '' (Metric.ball (extChartAt I p p) r ∩ interior (range I)) := by
    ext y
    constructor
    · rintro ⟨⟨hyS, hyB⟩, hyI⟩
      have hyChart : extChartAt I p y ∈ interior (extChartAt I p).target := by
        apply (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
          (chart_mem_atlas H p) ?_).mp hyI
        simpa only [extChartAt_source] using hyS
      refine ⟨extChartAt I p y, ⟨hyB, ?_⟩, (extChartAt I p).left_inv hyS⟩
      exact interior_mono (extChartAt_target_subset_range p) hyChart
    · rintro ⟨v, hv, rfl⟩
      have hvt := hsub ⟨hv.1, interior_subset hv.2⟩
      have hvi : v ∈ interior (extChartAt I p).target :=
        (extChartAt_target_eventuallyEqSet_of_mem hvt).symm.mem_interior hv.2
      refine ⟨⟨(extChartAt I p).map_target hvt, ?_⟩, chart_inverse_interior I p hvi⟩
      simpa only [mem_preimage, (extChartAt I p).right_inv hvt] using hv.1
  rw [he]
  apply ((convex_ball (extChartAt I p p) r).inter I.convex_range.interior).isPreconnected.image
  exact (continuousOn_extChartAt_symm p).mono (fun _ hv => hsub ⟨hv.1, interior_subset hv.2⟩)

private theorem connected_native_interior [ConnectedSpace M] : IsConnected (I.interior M) := by
  have hne : (I.interior M).Nonempty := by
    obtain ⟨p⟩ := (inferInstance : Nonempty M)
    obtain ⟨v, hv⟩ := interior_extChartAt_target_nonempty I p
    exact ⟨_, chart_inverse_interior I p hv⟩
  exact connected_of_dense_local_inter (dense_interior I) hne (locally_preconnected_inter_interior I)
end DescendantInterior

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)


theorem childCore_nonempty (c : ConnectedComponents Q.Carrier) : Nonempty (E.ChildCore c) := by
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (E.childCoreComponent c)
  exact ⟨⟨x, hx⟩⟩


theorem childCore_compact (c : ConnectedComponents Q.Carrier) : CompactSpace (E.ChildCore c) := by
  let := E.core_compact
  apply (isCompact_iff_compactSpace
    (s := {y : E.trace.tubes.core | ConnectedComponents.mk y = E.childCoreComponent c})).mp
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (E.childCoreComponent c)
  have he : {y : E.trace.tubes.core | ConnectedComponents.mk y = E.childCoreComponent c} =
      connectedComponent x := by
    ext y
    rw [← hx]
    exact ConnectedComponents.coe_eq_coe'
  change IsCompact {y : E.trace.tubes.core | ConnectedComponents.mk y = E.childCoreComponent c}
  rw [he]
  exact isClosed_connectedComponent.isCompact


theorem childCore_connected (c : ConnectedComponents Q.Carrier) : ConnectedSpace (E.ChildCore c) := by
  apply (isConnected_iff_connectedSpace
    (s := {y : E.trace.tubes.core | ConnectedComponents.mk y = E.childCoreComponent c})).mp
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (E.childCoreComponent c)
  have he : {y : E.trace.tubes.core | ConnectedComponents.mk y = E.childCoreComponent c} =
      connectedComponent x := by
    ext y
    rw [← hx]
    exact ConnectedComponents.coe_eq_coe'
  change IsConnected {y : E.trace.tubes.core | ConnectedComponents.mk y = E.childCoreComponent c}
  rw [he]
  exact isConnected_connectedComponent

theorem childCore_isOpen (c : ConnectedComponents Q.Carrier) :
    IsOpen {x : E.trace.tubes.core | ConnectedComponents.mk x = E.childCoreComponent c} := by
  let := E.core_locallyConnected
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (E.childCoreComponent c)
  have he : {y : E.trace.tubes.core | ConnectedComponents.mk y = E.childCoreComponent c} =
      connectedComponent x := by
    ext y
    rw [← hx]
    exact ConnectedComponents.coe_eq_coe'
  rw [he]
  exact isOpen_connectedComponent


def childCoreOpen (c : ConnectedComponents Q.Carrier) : TopologicalSpace.Opens E.trace.tubes.core :=
  ⟨{x | ConnectedComponents.mk x = E.childCoreComponent c}, E.childCore_isOpen c⟩

@[instance_reducible] def childCoreCharts (c : ConnectedComponents Q.Carrier) :
    ChartedSpace (EuclideanHalfSpace 3) (E.ChildCore c) :=
  let := E.coreCharts
  inferInstanceAs (ChartedSpace (EuclideanHalfSpace 3) (E.childCoreOpen c))


theorem childCore_isManifold (c : ConnectedComponents Q.Carrier) :
    let := E.childCoreCharts c
    IsManifold (𝓡∂ 3) ∞ (E.ChildCore c) := by
  let := E.coreCharts
  let := E.coreSmooth
  exact inferInstanceAs (IsManifold (𝓡∂ 3) ∞ (E.childCoreOpen c))

theorem childCore_boundary (c : ConnectedComponents Q.Carrier) :
    let := E.coreCharts
    let := E.childCoreCharts c
    (𝓡∂ 3).boundary (E.ChildCore c) =
      (Subtype.val : E.ChildCore c → E.trace.tubes.core) ⁻¹' (𝓡∂ 3).boundary E.trace.tubes.core := by
  let := E.coreCharts
  exact (𝓡∂ 3).boundary_open (u := E.childCoreOpen c)

theorem childCore_interior_nonempty (c : ConnectedComponents Q.Carrier) :
    let := E.childCoreCharts c
    ((𝓡∂ 3).interior (E.ChildCore c)).Nonempty := by
  let := E.childCoreCharts c
  let := E.childCore_isManifold c
  let := E.childCore_nonempty c
  obtain ⟨x⟩ := (inferInstance : Nonempty (E.ChildCore c))
  obtain ⟨v, hv⟩ := interior_extChartAt_target_nonempty (𝓡∂ 3) x
  have hvt : v ∈ (extChartAt (𝓡∂ 3) x).target := interior_subset hv
  let y := (extChartAt (𝓡∂ 3) x).symm v
  have hy : y ∈ (chartAt (EuclideanHalfSpace 3) x).source := by
    simpa only [extChartAt_source] using (extChartAt (𝓡∂ 3) x).map_target hvt
  refine ⟨y, ?_⟩
  apply ((𝓡∂ 3).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace 3) x) hy).mpr
  change (extChartAt (𝓡∂ 3) x) y ∈ interior (extChartAt (𝓡∂ 3) x).target
  simpa only [y, (extChartAt (𝓡∂ 3) x).right_inv hvt] using hv

theorem childCore_interior_connected (c : ConnectedComponents Q.Carrier) :
    let := E.childCoreCharts c
    IsConnected ((𝓡∂ 3).interior (E.ChildCore c)) := by
  let := E.childCoreCharts c
  let := E.childCore_isManifold c
  let := E.childCore_connected c
  exact DescendantInterior.connected_native_interior (𝓡∂ 3)

theorem childParent_unique (c : ConnectedComponents Q.Carrier) :
    ∃! parent : ConnectedComponents P.Carrier,
      ∀ x : E.ChildCore c, ConnectedComponents.mk x.1.1 = parent := by
  refine ⟨E.childParent c, E.childCore_mem_parent c, ?_⟩
  intro parent hp
  obtain ⟨x⟩ := E.childCore_nonempty c
  exact (hp x).symm.trans (E.childCore_mem_parent c x)

theorem rfs_actual_descendants (c : ConnectedComponents Q.Carrier) :
    let := E.childCoreCharts c
    Nonempty (E.ChildCore c) ∧ CompactSpace (E.ChildCore c) ∧ ConnectedSpace (E.ChildCore c) ∧
      IsManifold (𝓡∂ 3) ∞ (E.ChildCore c) ∧
      IsConnected ((𝓡∂ 3).interior (E.ChildCore c)) :=
  ⟨E.childCore_nonempty c, E.childCore_compact c, E.childCore_connected c,
    E.childCore_isManifold c, E.childCore_interior_connected c⟩

end SmoothCutCapTransition
end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/Descendants.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CollapseCoreFiber.lean ======
section


attribute [local instance]
  DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.SmoothCutCapTransition.coreCharts
  DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.SmoothCutCapTransition.coreSmooth

noncomputable section

open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem coreInclusion_not_mem_cap_of_interior (x : E.trace.tubes.core)
    (hx : (𝓡∂ 3).IsInteriorPoint x) (b : E.trace.tubes.Boundary) :
    E.trace.capping.coreInclusion x ∉ Set.range (E.trace.capping.cap b) := by
  intro h
  have hinter : E.trace.capping.coreInclusion x ∈
      Set.range E.trace.capping.coreInclusion ∩ Set.range (E.trace.capping.cap b) :=
    ⟨Set.mem_range_self x, h⟩
  rw [E.trace.capping.core_cap_intersection b] at hinter
  obtain ⟨y, hy⟩ := hinter
  have heq : E.trace.tubes.coreBoundarySphere b y = x :=
    E.trace.capping.coreEmbedding.injective hy
  have hb : x ∈ (𝓡∂ 3).boundary E.trace.tubes.core := by
    rw [E.core_boundary]
    exact Set.mem_iUnion.mpr ⟨b, y, heq⟩
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).mp hx hb

theorem range_childCoreIntoParent_mem_nhds (c : ConnectedComponents Q.Carrier)
    (x : E.ChildCore c) (hx : (𝓡∂ 3).IsInteriorPoint x.1) :
    Set.range (E.childCoreIntoParent c) ∈ 𝓝 (E.childCoreIntoParent c x) := by
  have hU : {z : E.trace.tubes.core | ConnectedComponents.mk z = E.childCoreComponent c} ∈
      𝓝 x.1 := (E.childCore_isOpen c).mem_nhds x.2
  have hW : (Subtype.val : E.trace.tubes.core → P.Carrier) ''
      {z : E.trace.tubes.core | ConnectedComponents.mk z = E.childCoreComponent c} ∈
      𝓝 (x.1.1 : P.Carrier) :=
    DifferentialGeometry.Topology.immersion_image_mem_nhds
      (E.core_induced.isImmersion.isImmersionAt x.1) (by simp [ThreeSpace]) hx hU
  have hpre := (continuous_subtype_val.continuousAt
    (x := E.childCoreIntoParent c x)).preimage_mem_nhds hW
  apply Filter.mem_of_superset hpre
  rintro y ⟨z, hz, hzy⟩
  exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩

theorem exists_childCore_interior_point (c : ConnectedComponents Q.Carrier) :
    ∃ x : E.ChildCore c, (𝓡∂ 3).IsInteriorPoint x.1 := by
  let := E.childCoreCharts c
  obtain ⟨x, hx⟩ := E.childCore_interior_nonempty c
  refine ⟨x, ?_⟩
  apply ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x.1).mpr
  intro hb
  have hxc : x ∈ (𝓡∂ 3).boundary (E.ChildCore c) := by
    rw [E.childCore_boundary c]
    exact hb
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).mp hx hxc

end SmoothCutCapTransition

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier}

namespace ComparisonSupport

variable (K : G.ComparisonSupport c)

private theorem localCollapse_mem_cap (b : G.ChildBoundary c)
    (w : Sphere 2 × Icc (K.level b) 0) :
    (G.static b.1).witness.collapse (K.collarParameter b w) ∈
      Set.range (G.static b.1).witness.cap := by
  let p := K.collarParameter b w
  by_cases htip : p.1.1.2 ≤ (G.static b.1).witness.tipCoordinate
  · rw [(G.static b.1).witness.collapse_tip p htip]
    obtain ⟨t, -, ht⟩ := (G.static b.1).witness.tip_interior
    exact ⟨t, ht⟩
  · have hz : p.1.1.2 ≤ 0 := by
      rw [show p.1.1.2 = (w.2 : ℝ) from K.collarParameter_snd b w]
      exact w.2.2.2
    have hr := (G.static b.1).witness.radial_range ⟨(lt_of_not_ge htip).le, hz⟩
    have hball : (G.static b.1).witness.radial p.1.1.2 • p.1.1.1.1 ∈
        standardCapClosedCore := by
      rw [standardCapClosedCore, Metric.mem_closedBall, dist_zero_right, norm_smul,
        spherePoint_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg hr.1]
      exact hr.2
    rw [(G.static b.1).witness.collapse_radial p (lt_of_not_ge htip) hz hball]
    rw [← (G.static b.1).witness.capChart_range]
    exact Set.mem_range_self _

private theorem childCoreInclusion_ne_cap (x : G.transition.ChildCore c)
    (hx : (𝓡∂ 3).IsInteriorPoint x.1) (b : G.ChildBoundary c) (t : ThreeBall) :
    (G.transition.childCoreInclusion c x).1 ≠
      (G.static b.1).inclusion ((G.static b.1).witness.cap t) := by
  intro h
  have heq : G.transition.trace.capping.coreInclusion x.1 =
      G.transition.trace.capping.cap b.1.1 t := by
    apply G.transition.trace.presentation.injective
    exact (G.transition.childCoreInclusionFun_eq c x).trans
      ((congrArg Sum.inl h).trans ((G.static b.1).cap_eq t).symm)
  exact G.transition.coreInclusion_not_mem_cap_of_interior x.1 hx b.1.1 ⟨t, heq.symm⟩

theorem rfs_whole_parent_map_preimage_childCoreInclusion (x : G.transition.ChildCore c)
    (hx : (𝓡∂ 3).IsInteriorPoint x.1) :
    K.canonicalWholeParentMap ⁻¹' {G.transition.childCoreInclusion c x} =
      {G.transition.childCoreIntoParent c x} := by
  ext y
  change K.canonicalWholeParentMap y = G.transition.childCoreInclusion c x ↔
    y = G.transition.childCoreIntoParent c x
  constructor
  · intro hy
    by_cases hs : y ∈ K.support.region
    · rw [K.support_eq] at hs
      rcases hs with hcore | hcollar
      · obtain ⟨z, rfl⟩ := hcore
        rw [K.rfs_whole_parent_map_childCore] at hy
        exact congrArg (G.transition.childCoreIntoParent c)
          (G.transition.childCoreInclusion_injective c hy)
      · obtain ⟨b, w, hw⟩ := Set.mem_iUnion.mp hcollar
        rw [← hw, K.rfs_whole_parent_map_collar] at hy
        obtain ⟨t, ht⟩ := K.localCollapse_mem_cap b w
        have h := congrArg Subtype.val hy
        rw [K.localCollapse_eq b _, ← ht] at h
        exact False.elim (childCoreInclusion_ne_cap x hx b t h.symm)
    · obtain ⟨b, hb⟩ := K.exterior_exists y hs
      rw [K.rfs_whole_parent_map_eq_tip_of_mem_exterior b hb] at hy
      obtain ⟨t, -, ht⟩ := (G.static b.1).witness.tip_interior
      have h := congrArg Subtype.val hy
      rw [K.tip_eq b, ← ht] at h
      exact False.elim (childCoreInclusion_ne_cap x hx b t h.symm)
  · rintro rfl
    exact K.rfs_whole_parent_map_childCore x

theorem rfs_whole_parent_map_locally_injective_at_childCore (x : G.transition.ChildCore c)
    (hx : (𝓡∂ 3).IsInteriorPoint x.1) :
    ∃ U ∈ 𝓝 (G.transition.childCoreIntoParent c x),
      Set.InjOn K.canonicalWholeParentMap U := by
  refine ⟨Set.range (G.transition.childCoreIntoParent c),
    G.transition.range_childCoreIntoParent_mem_nhds c x hx, ?_⟩
  rintro y ⟨y', rfl⟩ z ⟨z', rfl⟩ h
  rw [K.rfs_whole_parent_map_childCore, K.rfs_whole_parent_map_childCore] at h
  exact congrArg (G.transition.childCoreIntoParent c)
    (G.transition.childCoreInclusion_injective c h)

theorem exists_rfs_whole_parent_map_singleton_fiber :
    ∃ x : G.transition.ChildCore c,
      (𝓡∂ 3).IsInteriorPoint x.1 ∧
      K.canonicalWholeParentMap ⁻¹' {G.transition.childCoreInclusion c x} =
        {G.transition.childCoreIntoParent c x} := by
  obtain ⟨x, hx⟩ := G.transition.exists_childCore_interior_point c
  exact ⟨x, hx, K.rfs_whole_parent_map_preimage_childCoreInclusion x hx⟩

end ComparisonSupport
end GeometricCutoffRecord
end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CollapseCoreFiber.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CoreSurvivorLift.lean ======
section


attribute [local instance]
  DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.SmoothCutCapTransition.coreCharts
  DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.SmoothCutCapTransition.coreSmooth

noncomputable section

open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord.ComparisonSupport
variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier} (K : G.ComparisonSupport c)

private theorem exists_isOpen_survivor_neighborhood (x : G.transition.ChildCore c)
    (hx : (𝓡∂ 3).IsInteriorPoint x.1) :
    ∃ U : Set (G.Parent c).Carrier, IsOpen U ∧
      G.transition.childCoreIntoParent c x ∈ U ∧
      ∀ y ∈ U, ∃ z : G.transition.ChildCore c,
        G.transition.childCoreIntoParent c z = y ∧
        K.canonicalWholeParentMap y = G.transition.childCoreInclusion c z := by
  obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp
    (G.transition.range_childCoreIntoParent_mem_nhds c x hx)
  refine ⟨U, hUopen, hxU, ?_⟩
  intro y hy
  obtain ⟨z, hz⟩ := hU hy
  exact ⟨z, hz, hz ▸ K.rfs_whole_parent_map_childCore z⟩

theorem exists_smooth_survivor_lift (x : G.transition.ChildCore c)
    (hx : (𝓡∂ 3).IsInteriorPoint x.1) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (H.event i).old := (H.event i).oldCharts
    ∃ U : TopologicalSpace.Opens (G.Parent c).Carrier,
      G.transition.childCoreIntoParent c x ∈ U ∧
      ∃ σ : U → (H.event i).old,
        ContMDiff ThreeModel (𝓡∂ 3) ∞ σ ∧
        (∀ y, (σ y).1.1 = y.1.1) ∧
        (∀ y, (H.event i).oldOutput (σ y) = (K.canonicalWholeParentMap y.1).1) := by
  classical
  let oldCharts : ChartedSpace (EuclideanHalfSpace 3) (H.event i).old := (H.event i).oldCharts
  let oldSmooth : IsManifold (𝓡∂ 3) ∞ (H.event i).old := (H.event i).oldSmooth
  obtain ⟨V, hVopen, hxV, hV⟩ := K.exists_isOpen_survivor_neighborhood x hx
  let U : TopologicalSpace.Opens (G.Parent c).Carrier := ⟨V, hVopen⟩
  choose z hz hzmap using fun y : U => hV y.1 y.2
  let σ : U → (H.event i).old := fun y =>
    ⟨(z y).1, childCore_subset_old (z y)⟩
  have hσval : ∀ y : U, (σ y).1.1 = y.1.1 := fun y => congrArg Subtype.val (hz y)
  have hσcomp : ((fun q : (H.event i).old => q.1.1) ∘ σ) =
      (fun y : U => y.1.1) := funext hσval
  have hσcont : Continuous σ :=
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal).continuous_iff.mpr
      (by
        change Continuous ((fun q : (H.event i).old => q.1.1) ∘ σ)
        rw [hσcomp]
        exact continuous_subtype_val.comp continuous_subtype_val)
  have hσsmooth : ContMDiff ThreeModel (𝓡∂ 3) ∞ σ := by
    rw [ContMDiff.iff_comp_isImmersion (H.event i).old_induced.isImmersion]
    refine ⟨hσcont, ?_⟩
    rw [hσcomp]
    exact (contMDiff_subtype_val (U := (H.stage i.castSucc).componentOpen
      (G.transition.childParent c))).comp (contMDiff_subtype_val (U := U))
  refine ⟨U, hxV, σ, hσsmooth, hσval, ?_⟩
  intro y
  change (H.event i).oldOutput ⟨(z y).1, childCore_subset_old (z y)⟩ = _
  rw [oldOutput_eq_childCoreInclusion]
  exact congrArg Subtype.val (hzmap y).symm

end GeometricCutoffRecord.ComparisonSupport
end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CoreSurvivorLift.lean ======
