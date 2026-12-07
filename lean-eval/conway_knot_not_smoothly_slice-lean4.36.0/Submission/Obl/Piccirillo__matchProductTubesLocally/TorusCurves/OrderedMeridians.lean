-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/OrderedMeridians.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.EssentialLongitude

/-! The disks of disjoint essential circles in the meridian annulus are nested. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Metric Function Topology Bornology Submission.Lib.SquareTubeGeometry

private theorem choose_side {X : Type*} [TopologicalSpace X] {K D : Set X}
    (pc : IsPreconnected K) (dis : Disjoint K (frontier D)) :
    K ⊆ interior D ∨ K ⊆ interior Dᶜ := by
  apply pc.subset_or_subset isOpen_interior isOpen_interior
    (disjoint_left.mpr (fun _ hi ho => (interior_subset (s := Dᶜ) ho) (interior_subset hi)))
  rw [← compl_frontier_eq_union_interior]
  exact disjoint_left.mp dis

/-- Two disk regions with a common point lie strictly inside one another when their
rims are disjoint. The exterior point rules out a pair covering the whole surface. -/
theorem nested_of_disjoint_frontiers {X : Type*} [TopologicalSpace X] {D E : Set X}
    (di : IsPreconnected D) (de : IsPreconnected Dᶜ) (er : IsPreconnected (frontier E))
    (dis : Disjoint (frontier D) (frontier E)) (inside : (D ∩ E).Nonempty)
    (outside : (D ∪ E)ᶜ.Nonempty) : D ⊆ interior E ∨ E ⊆ interior D := by
  rcases choose_side er dis.symm with h | h
  · right
    have extpc : IsPreconnected (interior D)ᶜ := by
      rw [← closure_compl]
      exact de.closure
    have edis : Disjoint (interior D)ᶜ (frontier E) :=
      disjoint_left.mpr (fun _ hx he => hx (h he))
    obtain ⟨z,hz⟩ := outside
    have ho : (interior D)ᶜ ⊆ interior Eᶜ := (choose_side extpc edis).resolve_left (by
      intro hi
      have zo : z ∉ interior D := fun hzD => hz (Or.inl (interior_subset hzD))
      exact hz (Or.inr (interior_subset (hi zo))))
    intro x hx
    by_contra hn
    exact (interior_subset (s := Eᶜ) (ho hn)) hx
  · left
    have dd : Disjoint D (frontier E) := disjoint_left.mpr
      (fun _ hd he => (interior_subset (s := Dᶜ) (h he)) hd)
    obtain ⟨z,hd,he⟩ := inside
    exact (choose_side di dd).resolve_right (fun ho => (interior_subset (s := Eᶜ) (ho hd)) he)

/-- A filled planar model for an essential meridian loop. -/
structure EssentialMeridianDisk (w : C(Square,MeridianAnnulus)) where
  chart : Plane ≃ₜ Plane
  rim : chart '' sphere 0 1 = range (fun z => meridianPoint (w z))
  inner : meridianDisk 1 ⊆ interior (chart '' closedBall 0 1)
  outer : chart '' closedBall 0 1 ⊆ ball 0 2

theorem essential_meridian_disk (w : C(Square,MeridianAnnulus)) (wi : Injective w)
    (wn : ¬ w.Nullhomotopic) (wh : ∀ z, (w z).1.val ∈ Ioo (0 : ℝ) 1) :
    Nonempty (EssentialMeridianDisk w) := by
  let f : C(Square,Plane) := ⟨fun z => meridianPoint (w z),continuous_meridianPoint.comp w.continuous⟩
  obtain ⟨e,he⟩ := planar_jordan f (meridianPoint_injective.comp wi)
  obtain ⟨hi,ho⟩ := essential_meridian_bounds w wn wh e he
  exact ⟨⟨e,he,hi,ho⟩⟩

namespace EssentialMeridianDisk

variable {w v : C(Square,MeridianAnnulus)}

def region (D : EssentialMeridianDisk w) := D.chart '' closedBall (0:Plane) 1

theorem frontier_region (D : EssentialMeridianDisk w) :
    frontier D.region = range (fun z => meridianPoint (w z)) := by
  rw [region,←D.chart.image_frontier,frontier_closedBall _ one_ne_zero,D.rim]

/-- The inclusion order on the filled regions strictly compares every two disjoint
essential meridian loops. -/
theorem comparable (D : EssentialMeridianDisk w) (E : EssentialMeridianDisk v)
    (d : Disjoint (range w) (range v)) : D.region ⊆ interior E.region ∨ E.region ⊆ interior D.region := by
  let : ConnectedSpace Square :=
    Submission.Lib.RoundTubeGeometry.squareAngle.connectedSpace_iff.mpr inferInstance
  have pc : IsPreconnected D.region := (isConnected_closedBall zero_le_one).isPreconnected.image
    _ D.chart.continuous.continuousOn
  have extpc : IsPreconnected D.regionᶜ := preconnected_disk_exterior (D.chart : C(Plane,Plane))
    D.chart.isOpenMap (fun x => ⟨univ,isOpen_univ,mem_univ x,D.chart.injective.injOn⟩) D.chart.injective.injOn
  have ec : Continuous fun z => meridianPoint (v z) := continuous_meridianPoint.comp v.continuous
  have z0 : (0 : Plane) ∈ meridianDisk 1 := mem_closedBall_self zero_le_one
  refine nested_of_disjoint_frontiers (D := D.region) (E := E.region) pc extpc (E.frontier_region.symm ▸ isPreconnected_range ec) ?_
    ⟨0,interior_subset (D.inner z0),interior_subset (E.inner z0)⟩ ?_
  · rw [D.frontier_region,E.frontier_region]
    apply disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ ⟨u,hu⟩
    exact disjoint_left.mp d (mem_range_self z) ⟨u,meridianPoint_injective hu⟩
  · let x : Plane := (2,0)
    have hx : x ∉ ball (0:Plane) 2 := by simp [x,mem_ball_zero_iff,Prod.norm_def]
    exact ⟨x,fun h => hx (h.elim (fun h => D.outer h) (fun h => E.outer h))⟩

end EssentialMeridianDisk

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
