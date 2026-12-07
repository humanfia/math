-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/LiftedEdge.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/LiftedEdge.lean.
-- Adapted from LOT o011, branch x0254, d94b553, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/LiftedEdge.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.TubeChart

/-! Marked prism charts in spaces locally projected onto physical three-space. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.SpatialPrism

open Set Function Filter Topology

noncomputable section

/-- A condition holding on neighborhoods of an entire compact parameter
fiber holds uniformly for nearby values of the other parameter. -/
theorem uniform_at_fiber {T K : Type*} [TopologicalSpace T] [TopologicalSpace K] [CompactSpace K]
    {t : T} {P : T → K → Prop} (h : ∀ k, ∀ᶠ z : T × K in 𝓝 (t,k), P z.1 z.2) :
    ∀ᶠ s in 𝓝 t, ∀ k, P s k := by
  let S := {z : T × K | P z.1 z.2}
  have sub : ({t} : Set T) ×ˢ (univ : Set K) ⊆ interior S := by
    rintro ⟨s,k⟩ ⟨hs,_⟩
    obtain rfl := mem_singleton_iff.mp hs
    exact mem_interior_iff_mem_nhds.mpr (h k)
  obtain ⟨U,V,oU,_,tU,allV,inside⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior sub
  filter_upwards [oU.mem_nhds (tU (mem_singleton _))] with s hs k
  exact interior_subset (inside (show (s,k) ∈ U ×ˢ V from ⟨hs,allV (mem_univ _)⟩))

/-- A local homeomorphism has one inverse chart on a neighborhood of a
whole compact set on which the projection is injective. -/
theorem chart_of_compact_mark {Y E : Type*} [TopologicalSpace Y] [TopologicalSpace E] [T2Space E]
    [Nonempty Y] {q : Y → E} (hq : IsLocalHomeomorph q) {K : Set Y} (compact : IsCompact K)
    (injective : InjOn q K) : ∃ e : OpenPartialHomeomorph Y E, (e : Y → E) = q ∧ K ⊆ e.source := by
  obtain ⟨U,op,sub,inj⟩ := injective.exists_isOpen_superset compact (fun _ _ => hq.continuous.continuousAt)
    (fun x _ => by
      obtain ⟨V,oV,hV,iV⟩ := hq.isLocallyInjective x
      exact ⟨V,oV.mem_nhds hV,iV⟩)
  exact ⟨OpenPartialHomeomorph.ofContinuousOpen inj.toPartialEquiv hq.continuous.continuousOn hq.isOpenMap op,rfl,sub⟩

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]

structure LiftedArc (q : Y → E) (C : SpatialPrism E) where
  path : C(unitInterval,Y)
  projects : ∀ t, q (path t) = C.core t.val

structure ArcChart {q : Y → E} {C : SpatialPrism E} (L : LiftedArc q C) where
  chart : OpenPartialHomeomorph Y E
  projects : (chart : Y → E) = q
  contains : ∀ t, L.path t ∈ chart.source

theorem LiftedArc.choose_chart {q : Y → E} {C : SpatialPrism E} (L : LiftedArc q C)
    (hq : IsLocalHomeomorph q) : Nonempty (ArcChart L) := by
  let : Nonempty Y := ⟨L.path 0⟩
  have inj : InjOn q (range L.path) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ eq
    rw [L.projects,L.projects] at eq
    exact congrArg L.path (Subtype.ext (C.core_injective eq))
  obtain ⟨e,h,sub⟩ := chart_of_compact_mark hq (isCompact_range L.path.continuous) inj
  exact ⟨⟨e,h,fun t => sub (mem_range_self t)⟩⟩

namespace ArcChart

variable {q : Y → E} {C : SpatialPrism E} {L : LiftedArc q C} (A : ArcChart L)

def liftCell (ε : ℝ) (x : PrismCoordinates) : Y := A.chart.symm (C.cell ε x)

theorem target_core (t : unitInterval) : C.core t.val ∈ A.chart.target := by
  rw [← L.projects t,← congrFun A.projects (L.path t)]
  exact A.chart.map_source (A.contains t)

theorem at_core (t : unitInterval) : A.chart.symm (C.core t.val) = L.path t := by
  rw [← L.projects t,← congrFun A.projects (L.path t)]
  exact A.chart.left_inv (A.contains t)

theorem zero_lift (u : UnitCell) : A.liftCell 0 (expand 0 u) = L.path u.2 := by
  rw [liftCell,C.zero_cell,A.at_core]

theorem continuous_zero (u : UnitCell) :
    ContinuousAt (fun z : ℝ × UnitCell => A.liftCell z.1 (expand z.1 z.2)) (0,u) := by
  have hit : C.cell 0 (expand 0 u) ∈ A.chart.target := (C.zero_cell u) ▸ A.target_core u.2
  exact ContinuousAt.comp (g := A.chart.symm)
    (f := fun z : ℝ × UnitCell => C.cell z.1 (expand z.1 z.2)) (x := (0,u))
    (A.chart.symm.continuousAt hit) C.continuous_expanded.continuousAt

theorem small_cells : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ u : UnitCell, C.cell ε (expand ε u) ∈ A.chart.target := by
  apply uniform_at_fiber
  intro u
  exact C.continuous_expanded.continuousAt (A.chart.open_target.mem_nhds ((C.zero_cell u) ▸ A.target_core u.2))

theorem project_cell {ε : ℝ} {p : PrismCoordinates} (inside : C.cell ε p ∈ A.chart.target) :
    q (A.liftCell ε p) = C.cell ε p := (congrFun A.projects _).symm.trans (A.chart.right_inv inside)

end ArcChart
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.SpatialPrism
