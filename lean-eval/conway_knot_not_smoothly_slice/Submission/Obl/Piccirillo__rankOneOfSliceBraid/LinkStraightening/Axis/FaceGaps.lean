-- Adapted from this LOT tree, o154/x0452 at 513ffab, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/FaceGaps.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CoarseCrossings
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SeamCrossings
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.OrderedCuts

open Set Geometry Filter Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

theorem small_face_in_skeleton {K : Mesh} {s : Finset R3} (face : s ∈ K.faces) (dim : s.card ≤ 2) :
    convexHull ℝ (s : Set R3) ⊆ edgeSkeleton K := by
  classical
  intro x hx
  rcases dim.eq_or_lt with two | one
  · obtain ⟨u,v,_,rfl⟩ := Finset.card_eq_two.mp two
    exact ⟨u,v,face,by simpa only [Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using hx⟩
  · rw [convexHull_eq_self.mpr (Finset.card_le_one_iff_subsingleton.mp (by omega)).convex] at hx
    have vf := K.down_closed face (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
    exact ⟨x,x,by simpa using vf,left_mem_segment ..⟩

theorem unique_triangle_off_skeleton {K : Mesh} (dim : ∀ s ∈ K.faces, s.card ≤ 3)
    {x : R3} (off : x ∉ edgeSkeleton K) {s t : Finset R3} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hitS : x ∈ convexHull ℝ (s : Set R3)) (hitT : x ∈ convexHull ℝ (t : Set R3)) : s = t := by
  classical
  have meet := K.inter_subset_convexHull hs ht ⟨hitS,hitT⟩
  rw [← Finset.coe_inter] at meet
  have nh := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x,meet⟩)
  have face := K.down_closed hs (Finset.inter_subset_left (s₂ := t)) nh
  have large : 3 ≤ (s ∩ t).card := by
    by_contra! h
    exact off (small_face_in_skeleton face (by omega) meet)
  exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left ((dim _ hs).trans large)).symm.trans
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_right ((dim _ ht).trans large))

/-- The closure of a connected part of a finite two-dimensional mesh away
from its one-skeleton belongs to a single coarse triangle. -/
theorem connected_in_coarse_face {K : Mesh} (fin : K.faces.Finite) (dim : ∀ s ∈ K.faces, s.card ≤ 3)
    {S : Set R3} (con : IsConnected S) (sub : S ⊆ K.space) (clear : Disjoint S (edgeSkeleton K)) :
    ∃ s ∈ K.faces, s.card = 3 ∧ closure S ⊆ convexHull ℝ (s : Set R3) := by
  classical
  have obtainFace (x : S) := K.mem_space_iff.mp (sub x.property)
  choose s hs hit using obtainFace
  have lc : IsLocallyConstant s := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually
      (eventually_in_incident_faces fin x.val)] with y hy
    exact unique_triangle_off_skeleton dim (Set.disjoint_left.mp clear x.property)
      (hs y) (hs x) (hy (s y) (hs y) (hit y)) (hit x)
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp con.isPreconnected
  obtain ⟨p,hp⟩ := con.nonempty
  let z : S := ⟨p,hp⟩
  refine ⟨s z,hs z,le_antisymm (dim _ (hs z)) ?_,?_⟩
  · by_contra! h
    exact Set.disjoint_left.mp clear hp (small_face_in_skeleton (hs z) (by omega) (hit z))
  · apply closure_minimal _ ((s z).finite_toSet.isCompact_convexHull ℝ).isClosed
    intro x hx
    let y : S := ⟨x,hx⟩
    exact (lc.apply_eq_of_preconnectedSpace y z) ▸ hit y

/-- Crossing times divide each trace into closed arcs in coarse triangles.
Distinct arcs assigned to one triangle are disjoint even at their endpoints. -/
structure FaceGaps (K : Mesh) (f : ℝ → R3) where
  cuts : Finset ℝ
  interior : (cuts : Set ℝ) = Ioo 0 1 ∩ f ⁻¹' edgeSkeleton K
  order : OrderedCuts 0 1 cuts
  face : Fin (cuts.card+1) → Finset R3
  member : ∀ i, face i ∈ K.faces
  triangle : ∀ i, (face i).card = 3
  closed_arc : ∀ i, MapsTo f (order.closedGap i) (convexHull ℝ (face i : Set R3))
  open_arc : ∀ i, Disjoint (f '' order.gap i) (edgeSkeleton K)
  disjoint : ∀ i j, i ≠ j → face i = face j → Disjoint (f '' order.closedGap i) (f '' order.closedGap j)

theorem subdivide_crosscut {K : Mesh} (fin : K.faces.Finite) (dim : ∀ s ∈ K.faces, s.card ≤ 3)
    {f : ℝ → R3} (con : Continuous f) (inj : InjOn f (Icc 0 1)) (inside : MapsTo f (Icc 0 1) K.space)
    (finite : (Ioo (0:ℝ) 1 ∩ f ⁻¹' edgeSkeleton K).Finite)
    (switch : ∀ t ∈ Ioo (0:ℝ) 1, f t ∈ edgeSkeleton K → ∀ s ∈ K.faces, s.card = 3 →
      ¬ ∀ᶠ u in 𝓝 t, f u ∈ convexHull ℝ (s : Set R3)) : Nonempty (FaceGaps K f) := by
  classical
  let C := finite.toFinset
  have eqC : (C:Set ℝ) = Ioo 0 1 ∩ f ⁻¹' edgeSkeleton K := finite.coe_toFinset
  let P := order_cuts (zero_lt_one' ℝ) C (eqC ▸ inter_subset_left)
  have clear (i : Fin (C.card+1)) : Disjoint (f '' P.gap i) (edgeSkeleton K) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨t,ht,rfl⟩ hit
    have tI : t ∈ Ioo 0 1 := ⟨(P.in_interval _).1.trans_lt ht.1,ht.2.trans_le (P.in_interval _).2⟩
    exact Set.disjoint_left.mp (P.gap_avoids i) ht (P.image.symm ▸ Or.inr (Or.inr (eqC.symm ▸ ⟨tI,hit⟩)))
  have owned (i : Fin (C.card+1)) : ∃ s ∈ K.faces, s.card = 3 ∧
      MapsTo f (P.closedGap i) (convexHull ℝ (s : Set R3)) := by
    have inc := (inside.mono_left ((Ioo_subset_Icc_self (a := P.time i.castSucc) (b := P.time i.succ)).trans
      (P.closedGap_subset i))).image_subset
    obtain ⟨s,hs,card,hull⟩ := connected_in_coarse_face fin dim ((isConnected_Ioo (P.increasing i)).image f
      con.continuousOn) inc (clear i)
    refine ⟨s,hs,card,?_⟩
    have cl := (mapsTo_image f (P.gap i)).closure con
    simpa only [OrderedCuts.closedGap,OrderedCuts.gap,closure_Ioo (P.increasing i).ne] using cl.mono_right hull
  choose face member triangle contained using owned
  have ordered {i j : Fin (C.card+1)} (before : i < j) (same : face i = face j) :
      Disjoint (f '' P.closedGap i) (f '' P.closedGap j) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
    have vu := inj (P.closedGap_subset j hv) (P.closedGap_subset i hu) eq
    subst v
    obtain ⟨join,ut⟩ := P.adjacent_of_mem before hu hv
    have lt := P.increasing i
    have gt := P.increasing j
    rw [← join] at gt
    have mid : P.time i.succ ∈ Ioo 0 1 := ⟨(P.in_interval _).1.trans_lt lt,gt.trans_le (P.in_interval _).2⟩
    have hit := (P.internal_iff mid).mpr ⟨i,j,join,rfl⟩
    have cut : P.time i.succ ∈ Ioo 0 1 ∩ f ⁻¹' edgeSkeleton K := eqC ▸ hit
    apply switch _ mid cut.2 _ (member i) (triangle i)
    filter_upwards [P.shared_neighborhood join] with w both
    exact both.elim (fun hi => contained i hi) (fun hj => same ▸ contained j hj)
  exact ⟨⟨C,eqC,P,face,member,triangle,contained,clear,fun i j ne same =>
    (lt_or_gt_of_ne ne).elim (fun l => ordered l same) (fun g => (ordered g same.symm).symm)⟩⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
