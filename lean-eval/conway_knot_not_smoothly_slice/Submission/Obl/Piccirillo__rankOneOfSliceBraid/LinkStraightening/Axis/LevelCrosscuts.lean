-- Namespace-preserving proof step from o154/x0408 at e87dc52 in this LOT tree.
-- Adapted from this LOT tree, o154/x0374 at 4081ede, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/LevelCrosscuts.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CrosscutGraph
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PolygonalChains

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
  (Mesh thirds vertex_of_face cutPoint cutPoint_unique height_cutPoint)

def AffineOnMesh (B : Mesh) (f : R3 → ℝ) : Prop :=
  ∀ t ∈ B.faces, ∃ L : R3 →ᵃ[ℝ] ℝ, EqOn f L (convexHull ℝ (t : Set R3))

namespace LevelEdge

variable {B : Mesh} {height : R3 → ℝ} {c : ℝ}

noncomputable def point (e : LevelEdge B height c) : R3 :=
  AffineMap.lineMap e.low e.high ((c-height e.low)/(height e.high-height e.low))

theorem point_mem (e : LevelEdge B height c) : e.point ∈ segment ℝ e.low e.high := by
  apply lineMap_mem_segment ℝ _ _
  exact ⟨div_nonneg (sub_nonneg.mpr e.below.le) (sub_nonneg.mpr (e.below.trans e.above).le),
    (div_le_one (sub_pos.mpr (e.below.trans e.above))).mpr (sub_le_sub_right e.above.le _)⟩

private theorem point_eq_cut (e : LevelEdge B height c) {L : R3 →ᵃ[ℝ] ℝ}
    (lo : L e.low = height e.low) (hi : L e.high = height e.high) :
    e.point = cutPoint L c e.low e.high := by simp only [point,cutPoint,lo,hi]

theorem point_height (aff : AffineOnMesh B height) (e : LevelEdge B height c) : height e.point = c := by
  obtain ⟨L,h⟩ := aff _ e.edge
  rw [Finset.coe_insert,Finset.coe_singleton,convexHull_pair] at h
  have lo := (h (left_mem_segment ℝ e.low e.high)).symm
  have hi := (h (right_mem_segment ℝ e.low e.high)).symm
  rw [h e.point_mem,e.point_eq_cut lo hi]
  exact height_cutPoint (by rw [lo,hi]; exact (e.below.trans e.above).ne)

theorem point_injective (aff : AffineOnMesh B height) (reg : ∀ v ∈ B.vertices, height v ≠ c) :
    Function.Injective (point (B := B) (height := height) (c := c)) := by
  classical
  intro e f he
  let s : Finset R3 := {e.low,e.high}
  let t : Finset R3 := {f.low,f.high}
  have es : e.point ∈ convexHull ℝ (s : Set R3) := by simpa [s,convexHull_pair] using e.point_mem
  have ft : f.point ∈ convexHull ℝ (t : Set R3) := by simpa [t,convexHull_pair] using f.point_mem
  have isect := B.inter_subset_convexHull e.edge f.edge ⟨es,he ▸ ft⟩
  change e.point ∈ convexHull ℝ ((s : Set R3) ∩ (t : Set R3)) at isect
  rw [← Finset.coe_inter] at isect
  have two : 2 ≤ (s ∩ t).card := by
    by_contra! hcard
    have small : ((s ∩ t : Finset R3) : Set R3).Subsingleton := Finset.card_le_one_iff_subsingleton.mp (by omega)
    rw [convexHull_eq_self.mpr small.convex] at isect
    have hv : e.point ∈ B.vertices := vertex_of_face e.edge (Finset.mem_inter.mp isect).1
    exact reg _ hv (point_height aff e)
  have cardS : s.card = 2 := Finset.card_pair e.different
  have cardT : t.card = 2 := Finset.card_pair f.different
  have eq : s = t := (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (cardS ▸ two)).symm.trans
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (cardT ▸ two))
  have lo : e.low ∈ t := eq ▸ (by simp [s] : e.low ∈ s)
  have hi : e.high ∈ t := eq ▸ (by simp [s] : e.high ∈ s)
  simp only [t,Finset.mem_insert,Finset.mem_singleton] at lo hi
  exact ext (lo.resolve_right (fun h => (e.below.trans f.above).ne (congrArg height h)))
    (hi.resolve_left (fun h => (f.below.trans e.above).ne (congrArg height h.symm)))

theorem segment_in_level (aff : AffineOnMesh B height) {e f : LevelEdge B height c}
    (adj : (graph B height c).Adj e f) : segment ℝ e.point f.point ⊆ B.space ∩ height ⁻¹' {c} := by
  classical
  have face : ∃ s ∈ B.faces, (e.low ∈ s ∧ e.high ∈ s) ∧ f.low ∈ s ∧ f.high ∈ s := by
    rcases adj with ⟨lo,hs,_⟩ | ⟨hi,hs,_⟩
    · exact ⟨_,hs,by simp [lo]⟩
    · exact ⟨_,hs,by simp [hi]⟩
  obtain ⟨s,hs,es,fs⟩ := face
  let K := convexHull ℝ (s : Set R3)
  have ssub {u : LevelEdge B height c} (hu : u.low ∈ s ∧ u.high ∈ s) : u.point ∈ K :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hu.1)
      (subset_convexHull ℝ _ hu.2) u.point_mem
  obtain ⟨L,hL⟩ := aff s hs
  have lh (u : LevelEdge B height c) (hu : u.point ∈ K) : L u.point = c :=
    (hL hu).symm.trans (point_height aff u)
  intro x hx
  have xK : x ∈ K := (convex_convexHull ℝ _).segment_subset (ssub es) (ssub fs) hx
  refine ⟨B.convexHull_subset_space hs xK,?_⟩
  change height x = c
  rw [hL xK]
  exact (convex_singleton c).affine_preimage L |>.segment_subset (lh e (ssub es)) (lh f (ssub fs)) hx

/-- A boundary edge with a point on a regular level determines exactly one
oriented crossing there. The count of incident triangles is independent of
the orientation chosen for that boundary edge. -/
theorem point_on_boundary_edge (aff : AffineOnMesh B height) (reg : ∀ v ∈ B.vertices, height v ≠ c)
    {u v x : R3} (hs : ({u,v} : Finset R3) ∈ B.faces) (hx : x ∈ segment ℝ u v) (hc : height x = c) :
    ∃ e : LevelEdge B height c, x = e.point ∧ (e.low = u ∧ e.high = v ∨ e.low = v ∧ e.high = u) := by
  obtain ⟨L,agree⟩ := aff _ hs
  rw [Finset.coe_insert,Finset.coe_singleton,convexHull_pair] at agree
  have hlu := agree (left_mem_segment ℝ u v)
  have hlv := agree (right_mem_segment ℝ u v)
  have hlx : L x = c := (agree hx).symm.trans hc
  have vals : (height u < c ∧ c < height v) ∨ (height v < c ∧ c < height u) := by
    have low : height u < c ∨ height v < c := by
      by_contra! neg
      have gt (z : R3) (h : z = u ∨ z = v) : z ∈ L ⁻¹' Ioi c := by
        rcases h with rfl | rfl
        · change c < L z
          rw [← hlu]
          exact lt_of_le_of_ne neg.1 (reg _ (vertex_of_face hs (by simp))).symm
        · change c < L z
          rw [← hlv]
          exact lt_of_le_of_ne neg.2 (reg _ (vertex_of_face hs (by simp))).symm
      exact (not_lt_of_ge hlx.le) (((convex_Ioi c).affine_preimage L).segment_subset (gt u (Or.inl rfl))
        (gt v (Or.inr rfl)) hx)
    have high : c < height u ∨ c < height v := by
      by_contra! neg
      have gt (z : R3) (h : z = u ∨ z = v) : z ∈ L ⁻¹' Iio c := by
        rcases h with rfl | rfl
        · change L z < c
          rw [← hlu]
          exact lt_of_le_of_ne neg.1 (reg _ (vertex_of_face hs (by simp)))
        · change L z < c
          rw [← hlv]
          exact lt_of_le_of_ne neg.2 (reg _ (vertex_of_face hs (by simp)))
      exact (not_lt_of_ge hlx.ge) (((convex_Iio c).affine_preimage L).segment_subset (gt u (Or.inl rfl))
        (gt v (Or.inr rfl)) hx)
    grind
  rcases vals with ⟨hu,hv⟩ | ⟨hv,hu⟩
  · let e : LevelEdge B height c := ⟨u,v,hu,hv,hs⟩
    refine ⟨e,?_,Or.inl ⟨rfl,rfl⟩⟩
    rw [e.point_eq_cut hlu.symm hlv.symm]
    exact cutPoint_unique (by rw [← hlu,← hlv]; exact (hu.trans hv).ne) hx hlx
  · let e : LevelEdge B height c := ⟨v,u,hv,hu,by rwa [Finset.pair_comm]⟩
    refine ⟨e,?_,Or.inr ⟨rfl,rfl⟩⟩
    rw [e.point_eq_cut hlv.symm hlu.symm]
    exact cutPoint_unique (by rw [← hlv,← hlu]; exact (hv.trans hu).ne) (segment_symm ℝ u v ▸ hx) hlx

end LevelEdge

/-- The one-triangle edges of a triangulated surface. -/
def oneTriangleBoundary (B : Mesh) : Set R3 :=
  {x | ∃ u v : R3, ({u,v} : Finset R3) ∈ B.faces ∧ (thirds B u v).ncard = 1 ∧ x ∈ segment ℝ u v}

/-- A regular PL level with precisely two odd crossing edges contains a simple
polygonal crosscut. Its open part avoids the entire one-triangle boundary. -/
theorem polygonal_level_crosscut {B : Mesh} (finite : B.faces.Finite) {height : R3 → ℝ} {c : ℝ}
    (aff : AffineOnMesh B height) (reg : ∀ v ∈ B.vertices, height v ≠ c)
    (a b : LevelEdge B height c) (diff : a ≠ b) (odd : Odd (thirds B a.low a.high).ncard)
    (ends : ∀ e : LevelEdge B height c, Odd (thirds B e.low e.high).ncard → e = a ∨ e = b) :
    ∃ f : ℝ → R3, Continuous f ∧ Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas f ∧
      f 0 = a.point ∧ f 1 = b.point ∧ InjOn f (Icc 0 1) ∧ MapsTo f (Icc 0 1) (B.space ∩ height ⁻¹' {c}) ∧
      Disjoint (f '' Ioo 0 1) (oneTriangleBoundary B) := by
  obtain ⟨w,_⟩ := LevelEdge.crossing_path finite reg a b odd ends
  obtain ⟨f,cf,pf,fa,fb,sub,inj⟩ := plArc_of_graph_walk LevelEdge.point (fun _ _ e => LevelEdge.segment_in_level aff e)
    w ((LevelEdge.point_injective aff reg).ne diff)
  refine ⟨f,cf,pf,fa,fb,inj,sub,Set.disjoint_left.mpr ?_⟩
  rintro x ⟨t,ht,rfl⟩ ⟨u,v,hs,cnt,hx⟩
  have tt := Ioo_subset_Icc_self ht
  obtain ⟨e,et,coords⟩ := LevelEdge.point_on_boundary_edge aff reg hs hx (sub tt).2
  have es : (thirds B e.low e.high).ncard = 1 := by
    rcases coords with ⟨l,h⟩ | ⟨l,h⟩
    · rwa [l,h]
    · rw [l,h,show thirds B v u = thirds B u v from ?_]
      · exact cnt
      ext z
      change (z ≠ v ∧ z ≠ u ∧ {v,u,z} ∈ B.faces) ↔ (z ≠ u ∧ z ≠ v ∧ {u,v,z} ∈ B.faces)
      rw [Finset.insert_comm v u]
      tauto
  rcases ends e (es ▸ (by decide : Odd 1)) with rfl | rfl
  · exact ht.1.ne' (inj tt (by simp) (et.trans fa.symm))
  · exact ht.2.ne (inj tt (by simp) (et.trans fb.symm))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
