-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/PlanarDisk/IntrinsicCellwiseExtension.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/PlanarDisk/IntrinsicCellwiseExtension.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/PlanarDisk/IntrinsicCellwiseExtension.lean.
-- Adapted from same-tree o014, x0025/x0405 at 04837b3, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PlanarDisk/IntrinsicCellwiseExtension.lean.
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Adapted from LeanPool.ClassificationOfSurfaces, Moise/IntrinsicCellwiseExtension.lean.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan McCorvie, Jack McCarthy
-/

import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.Common
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.IntrinsicFaceExtension
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.PLApproximation
import LeanPool.ClassificationOfSurfaces.Moise.IntrinsicMidpointSubdivision
import Mathlib.CategoryTheory.Category.Init

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel

open LeanEval.Topology.ClassificationOfSurfaces LeanEval.Topology.ClassificationOfSurfaces.Moise
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

open scoped Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.IntrinsicTwoComplex

noncomputable section

namespace IntrinsicTwoComplex

open LeanEval.Topology.ClassificationOfSurfaces.Moise.IntrinsicTwoComplex

variable {K : IntrinsicTwoComplex} {h : K.realization → Plane}
  {hcont : Continuous h} {hinj : Function.Injective h}
  {D : K.VertexDiskControl h} {C : K.CentralTubeControl hcont hinj D}

private theorem exists_edge_between_small_carriers
    (t : K.Face) {s : Finset K.Vertex} (hsCard : s.card ≤ 2)
    {x : K.realization} (hxt : x ∈ K.faceCarrier t.1)
    (hxs : x ∈ K.faceCarrier s) :
    ∃ e : K.Edge, t.1 ∩ s ⊆ e.1 ∧ e.1 ⊆ t.1 ∧ x ∈ K.faceCarrier e.1 := by
  classical
  have hxInter : x ∈ K.faceCarrier (t.1 ∩ s) := by
    rw [← K.faceCarrier_inter]
    exact ⟨hxt, hxs⟩
  have hInterNonempty : (t.1 ∩ s).Nonempty := by
    by_contra h
    have hempty : t.1 ∩ s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hempty, K.faceCarrier_empty] at hxInter
    exact hxInter
  have hInterCard : (t.1 ∩ s).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans hsCard
  have hTwoLe : 2 ≤ t.1.card := by
    rw [K.faces_card t.1 t.2]
    norm_num
  obtain ⟨e, hInterE, hEt, hEcard⟩ :=
    Finset.exists_subsuperset_card_eq Finset.inter_subset_left hInterCard hTwoLe
  have heEdges : e ∈ K.edges := by
    apply Finset.mem_biUnion.mpr
    exact ⟨t.1, t.2, Finset.mem_powersetCard.mpr ⟨hEt, hEcard⟩⟩
  let E : K.Edge := ⟨e, heEdges⟩
  refine ⟨E, hInterE, hEt, ?_⟩
  intro v hvE
  apply hxInter v
  intro hvInter
  exact hvE (hInterE hvInter)

/-- A point of a face which is also carried by a set of at most two vertices lies on one of
that face's three intrinsic edges. -/
theorem exists_faceEdge_of_mem_small_carrier
    (t : K.Face) {s : Finset K.Vertex} (hsCard : s.card ≤ 2)
    {x : K.realization} (hxt : x ∈ K.faceCarrier t.1)
    (hxs : x ∈ K.faceCarrier s) :
    ∃ i : ZMod 3, x ∈ K.faceCarrier (K.faceEdge t i).1 := by
  obtain ⟨e, -, het, hxe⟩ := K.exists_edge_between_small_carriers t hsCard hxt hxs
  obtain ⟨i, hi⟩ := K.exists_faceEdge_eq_of_subset t e het
  exact ⟨i, by simpa only [hi] using hxe⟩

private theorem faceChart_mem_frontier_of_mem_small_carrier
    (t : K.Face) {s : Finset K.Vertex} (hsCard : s.card ≤ 2)
    {x : K.realization} (hxt : x ∈ K.faceCarrier t.1)
    (hxs : x ∈ K.faceCarrier s) :
    (K.facePlaneHomeomorph t ⟨x, hxt⟩).1 ∈ frontier standardFaceRegion := by
  obtain ⟨i, hxi⟩ := K.exists_faceEdge_of_mem_small_carrier t hsCard hxt hxs
  have hpSide : (K.facePlaneHomeomorph t ⟨x, hxt⟩).1 ∈
      standardTriangleCircle.edgeSegment i := by
    rw [← K.facePlaneHomeomorph_image_edge t i]
    exact ⟨⟨x, hxt⟩, hxi, rfl⟩
  have hpCarrier : (K.facePlaneHomeomorph t ⟨x, hxt⟩).1 ∈
      standardTriangleCircle.carrier :=
    Set.mem_iUnion.mpr ⟨i, hpSide⟩
  rw [standardTriangleCircle_carrier] at hpCarrier
  simpa only [standardFaceRegion, standardTrianglePlaneComplex_support] using hpCarrier

/-- The standard coordinate of a point shared by two distinct faces lies on the standard
triangle frontier. -/
theorem faceChart_mem_frontier_of_mem_distinct_faces
    {t u : K.Face} (htu : t ≠ u) {x : K.realization}
    (hxt : x ∈ K.faceCarrier t.1) (hxu : x ∈ K.faceCarrier u.1) :
    (K.facePlaneHomeomorph t ⟨x, hxt⟩).1 ∈ frontier standardFaceRegion := by
  classical
  have hInterCard : (t.1 ∩ u.1).card ≤ 2 := by
    by_contra h
    have hge : 3 ≤ (t.1 ∩ u.1).card := by omega
    have hle : (t.1 ∩ u.1).card ≤ 3 := by
      simpa [K.faces_card t.1 t.2] using
        Finset.card_le_card (Finset.inter_subset_left : t.1 ∩ u.1 ⊆ t.1)
    have hcard : (t.1 ∩ u.1).card = 3 := by omega
    have hinterT : t.1 ∩ u.1 = t.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
        rw [K.faces_card t.1 t.2, hcard])
    have htuSub : t.1 ⊆ u.1 := by
      rw [← hinterT]
      exact Finset.inter_subset_right
    have htuEq : t.1 = u.1 :=
      Finset.eq_of_subset_of_card_le htuSub (by
        rw [K.faces_card t.1 t.2, K.faces_card u.1 u.2])
    exact htu (Subtype.ext htuEq)
  have hxInter : x ∈ K.faceCarrier (t.1 ∩ u.1) := by
    rw [← K.faceCarrier_inter]
    exact ⟨hxt, hxu⟩
  exact K.faceChart_mem_frontier_of_mem_small_carrier t hInterCard hxt hxInter

/-- A point shared by distinct maximal intrinsic faces belongs to the global one-skeleton. -/
theorem mem_oneSkeleton_of_mem_distinct_faces
    {t u : K.Face} (htu : t ≠ u) {x : K.realization}
    (hxt : x ∈ K.faceCarrier t.1) (hxu : x ∈ K.faceCarrier u.1) :
    x ∈ K.oneSkeleton := by
  have hp := K.faceChart_mem_frontier_of_mem_distinct_faces htu hxt hxu
  have hpCarrier : (K.facePlaneHomeomorph t ⟨x, hxt⟩).1 ∈
      standardTriangleCircle.carrier := by
    rw [standardTriangleCircle_carrier]
    simpa only [standardFaceRegion, standardTrianglePlaneComplex_support] using hp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hpCarrier
  have hxi := K.facePlaneHomeomorph_symm_mem_edge t i hi
  have heq : ((K.facePlaneHomeomorph t).symm
      ⟨(K.facePlaneHomeomorph t ⟨x, hxt⟩).1,
        standardTrianglePlaneComplex.isCompact_support.isClosed.frontier_subset hp⟩).1 = x := by
    rw [show (⟨(K.facePlaneHomeomorph t ⟨x, hxt⟩).1,
        standardTrianglePlaneComplex.isCompact_support.isClosed.frontier_subset hp⟩ :
      standardFaceRegion) = K.facePlaneHomeomorph t ⟨x, hxt⟩ by rfl,
      (K.facePlaneHomeomorph t).symm_apply_apply]
  exact ⟨K.faceEdge t i, by simpa only [heq] using hxi⟩

/-- Lifting the standard coordinate of an intrinsic boundary point recovers that point. -/
theorem faceBoundaryLift_facePlaneHomeomorph
    (t : K.Face) {x : K.realization} (hxt : x ∈ K.faceCarrier t.1)
    (hp : (K.facePlaneHomeomorph t ⟨x, hxt⟩).1 ∈ frontier standardFaceRegion) :
    (K.faceBoundaryLift t
      ⟨(K.facePlaneHomeomorph t ⟨x, hxt⟩).1, hp⟩).1 = x := by
  change ((K.facePlaneHomeomorph t).symm
    ⟨(K.facePlaneHomeomorph t ⟨x, hxt⟩).1, _⟩).1 = x
  have hsubtype :
      (⟨(K.facePlaneHomeomorph t ⟨x, hxt⟩).1,
          standardFaceBoundary_mem_region
            ⟨(K.facePlaneHomeomorph t ⟨x, hxt⟩).1, hp⟩⟩ :
        standardFaceRegion) = K.facePlaneHomeomorph t ⟨x, hxt⟩ := by
    rfl
  rw [hsubtype, (K.facePlaneHomeomorph t).symm_apply_apply]

theorem faceBoundaryLift_mem_faceCarrier (t : K.Face) (p : StandardFaceBoundary) :
    (K.faceBoundaryLift t p).1 ∈ K.faceCarrier t.1 := by
  change ((K.facePlaneHomeomorph t).symm
    ⟨p.1, standardFaceBoundary_mem_region p⟩).1 ∈ K.faceCarrier t.1
  exact ((K.facePlaneHomeomorph t).symm
    ⟨p.1, standardFaceBoundary_mem_region p⟩).2

/-- Choose a maximal face containing a realization point. -/
noncomputable def containingFace (x : K.realization) : K.Face :=
  ⟨Classical.choose x.2.2, (Classical.choose_spec x.2.2).1⟩

theorem mem_faceCarrier_containingFace (x : K.realization) :
    x ∈ K.faceCarrier (K.containingFace x).1 :=
  (Classical.choose_spec x.2.2).2

/-- The original embedding on a triangle in its planar coordinates. -/
noncomputable def faceOriginalMap (t : K.Face) (p : Plane) : Plane := by
  classical
  exact if hp : p ∈ standardFaceRegion then
    h ((K.facePlaneHomeomorph t).symm ⟨p, hp⟩).1
  else 0

@[simp] theorem faceOriginalMap_apply (t : K.Face) (p : standardFaceRegion) :
    K.faceOriginalMap (h := h) t p.1 =
      h ((K.facePlaneHomeomorph t).symm p).1 := by
  simp [faceOriginalMap, p.2]

theorem continuousOn_faceOriginalMap (hcont : Continuous h) (t : K.Face) :
    ContinuousOn (K.faceOriginalMap (h := h) t) standardFaceRegion := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert hcont.comp
    (continuous_subtype_val.comp (K.facePlaneHomeomorph t).symm.continuous) using 1
  funext p
  exact K.faceOriginalMap_apply t p

theorem faceOriginalMap_mem_face_image (t : K.Face) (p : standardFaceRegion) :
    K.faceOriginalMap (h := h) t p.1 ∈ h '' K.faceCarrier t.1 := by
  refine ⟨((K.facePlaneHomeomorph t).symm p).1,
    ((K.facePlaneHomeomorph t).symm p).2, ?_⟩
  exact (K.faceOriginalMap_apply t p).symm

/-- A one-skeleton point lying in a face has a standard coordinate on that face's frontier. -/
theorem faceChart_mem_frontier_of_mem_oneSkeleton
    (t : K.Face) {x : K.realization} (hxt : x ∈ K.faceCarrier t.1)
    (hx : x ∈ K.oneSkeleton) :
    (K.facePlaneHomeomorph t ⟨x, hxt⟩).1 ∈ frontier standardFaceRegion := by
  obtain ⟨e, hxe⟩ := hx
  exact K.faceChart_mem_frontier_of_mem_small_carrier t
    (by rw [K.card_of_mem_edges e.2]) hxt hxe

/-- Conversely, the inverse face chart takes the standard frontier into the global
one-skeleton. -/
theorem mem_oneSkeleton_of_faceChart_mem_frontier
    (t : K.Face) {x : K.realization} (hxt : x ∈ K.faceCarrier t.1)
    (hp : (K.facePlaneHomeomorph t ⟨x, hxt⟩).1 ∈ frontier standardFaceRegion) :
    x ∈ K.oneSkeleton := by
  let p : StandardFaceBoundary := ⟨(K.facePlaneHomeomorph t ⟨x, hxt⟩).1, hp⟩
  have hlift := (K.faceBoundaryLift t p).2
  rw [K.faceBoundaryLift_facePlaneHomeomorph t hxt hp] at hlift
  exact hlift

/-- A finite embedded intrinsic two-complex has one positive separation radius for every
maximal face and every used vertex not belonging to that face. -/
theorem exists_uniform_vertex_face_separation
    (hcont : Continuous h) (hinj : Function.Injective h) :
    ∃ r : ℝ, 0 < r ∧
      ∀ (t : K.Face) (v : K.UsedVertex), v.1 ∉ t.1 →
        Disjoint (Metric.closedBall (h (K.vertexPoint v)) r)
          (Metric.cthickening r (h '' K.faceCarrier t.1)) := by
  classical
  let I := Option (K.Face × K.UsedVertex)
  let P : I → ℝ → Prop
    | none, _ => True
    | some (t, v), r =>
        v.1 ∈ t.1 ∨
          Disjoint (Metric.closedBall (h (K.vertexPoint v)) r)
            (Metric.cthickening r (h '' K.faceCarrier t.1))
  have hlocal : ∀ i : I, ∃ ε : ℝ, 0 < ε ∧
      ∀ r : ℝ, 0 < r → r < ε → P i r := by
    intro i
    rcases i with _ | ⟨t, v⟩
    · exact ⟨1, by norm_num, fun _ _ _ ↦ trivial⟩
    · by_cases hvt : v.1 ∈ t.1
      · exact ⟨1, by norm_num, fun _ _ _ ↦ Or.inl hvt⟩
      · have hdisjoint : Disjoint ({h (K.vertexPoint v)} : Set Plane)
            (h '' K.faceCarrier t.1) := by
          rw [Set.disjoint_singleton_left]
          rintro ⟨x, hxt, hvx⟩
          have hxv : x = K.vertexPoint v := hinj hvx
          rw [hxv] at hxt
          exact hvt ((K.vertexPoint_mem_faceCarrier_iff v t.1).mp hxt)
        have hcompact : IsCompact (h '' K.faceCarrier t.1) :=
          (K.faceCarrier_closed t.1).isCompact.image hcont
        obtain ⟨ε, hε, hthick⟩ := hdisjoint.exists_thickenings
          isCompact_singleton hcompact.isClosed
        refine ⟨ε, hε, fun r hr hrε ↦ Or.inr ?_⟩
        exact hthick.mono
          ((Metric.closedBall_subset_cthickening (Set.mem_singleton _) r).trans
            (Metric.cthickening_subset_thickening' hε hrε _))
          (Metric.cthickening_subset_thickening' hε hrε _)
  obtain ⟨ε, hε, huniform⟩ := exists_pos_uniform_fintype' P hlocal
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  refine ⟨r, hr, ?_⟩
  intro t v hvt
  have hP := huniform (some (t, v)) r hr (half_lt_self hε)
  rcases hP with hmem | hdis
  · exact (hvt hmem).elim
  · exact hdis

end IntrinsicTwoComplex

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
