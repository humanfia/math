-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/VertexBands.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.BandInduction

/-! Choosing bands to isolate the vertex heights of the original triangulation. -/

open Set Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

theorem Marked.connected {b : AffineBasis (Fin 4) ℝ R3} {S : Set R3} (hm : Marked b S) :
    IsConnected S := by
  obtain ⟨e,_⟩ := hm
  obtain ⟨g,_,_,hg⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_convexHull ℝ (range b)) ⟨_,b.centroid_mem_interior_convexHull⟩
    ((finite_range b).isCompact_convexHull ℝ).isBounded
  have hball : IsConnected (Metric.sphere (0 : R3) 1) :=
    isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [R3])) 0 (by norm_num)
  have hmodel : IsConnected (frontier (solid b)) := by
    rw [← g.isConnected_image]
    exact hg.symm ▸ hball
  let _ : ConnectedSpace (frontier (solid b)) := isConnected_iff_connectedSpace.mp hmodel
  exact isConnected_iff_connectedSpace.mpr (e.surjective.connectedSpace e.continuous)

private theorem right_gap {E : Set ℝ} (he : E.Finite) (x : E) :
    ∃ u : ℝ, x.val < u ∧ ∀ y ∈ E, x.val < y → u ≤ y := by
  have hf := (he.sdiff (t := {x.val})).isClosed
  have hn : (E \ {x.val})ᶜ ∈ 𝓝 x.val :=
    hf.isOpen_compl.mem_nhds (fun hx => hx.2 (mem_singleton _))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨x.val+r,by linarith,?_⟩
  intro y hy hxy
  by_contra! hh
  apply hb (a := y) _ ⟨hy,fun heq => hxy.ne' (mem_singleton_iff.mp heq)⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hxy)]
  linarith

/-- The open bands are pairwise disjoint, and any two distinct event heights have
a whole band between them. -/
theorem separating_bands {E : Set ℝ} (he : E.Finite) :
    ∃ bands : E → Set ℝ, (∀ i, IsOpen (bands i)) ∧ (∀ i, (bands i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (bands i) (bands j)) ∧
      ∀ i : E, ∀ y ∈ E, i.val < y → bands i ⊆ Ioo i.val y := by
  choose u hu hb using right_gap he
  refine ⟨fun i => Ioo i.val (u i),fun _ => isOpen_Ioo,fun i => nonempty_Ioo.mpr (hu i),?_,
    fun i y hy hxy t ht => ⟨ht.1,ht.2.trans_le (hb i y hy hxy)⟩⟩
  intro i j hn
  have hij : i.val ≠ j.val := Subtype.val_injective.ne hn
  apply disjoint_left.mpr
  intro t hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact hj.1.not_ge (hi.2.le.trans (hb i j j.2 h))
  · exact hi.1.not_ge (hj.2.le.trans (hb j i i.2 h))

/-- Every terminal sphere meets at most one of the designated heights, including
heights attained anywhere between its bottom and top. -/
theorem one_event_of_empty_probes {E : Set ℝ} {bands : E → Set ℝ}
    (hb : ∀ i : E, ∀ y ∈ E, i.val < y → bands i ⊆ Ioo i.val y)
    {S : Set R3} (hS : IsPreconnected S) {q : Frame}
    (hem : ∀ i, ∃ t ∈ bands i, (level q t) ⁻¹' S = ∅) :
    (E ∩ height q '' S).Subsingleton := by
  have hc := (hS.image _ (height q).continuous_of_finiteDimensional.continuousOn).ordConnected
  have hnot {x y : ℝ} (hxe : x ∈ E) (hye : y ∈ E) (hxs : x ∈ height q '' S)
      (hys : y ∈ height q '' S) (hxy : x < y) : False := by
    obtain ⟨t,ht,he⟩ := hem ⟨x,hxe⟩
    have hI := hb ⟨x,hxe⟩ y hye hxy ht
    obtain ⟨z,hz,heq⟩ := hc.out hxs hys ⟨hI.1.le,hI.2.le⟩
    have hz' : flatten q z ∈ (level q t) ⁻¹' S := by
      change level q t (flatten q z) ∈ S
      rwa [level_flatten q heq]
    exact he.symm ▸ (show flatten q z ∉ (∅ : Set SlicePlane) from notMem_empty _) <| hz'
  intro x hx y hy
  exact le_antisymm (not_lt.mp (hnot hy.1 hx.1 hy.2 hx.2)) (not_lt.mp (hnot hx.1 hy.1 hx.2 hy.2))

/-- A finite set of original events reduces to at most one event in each surviving
sphere, while one may preserve arbitrary data through the flat cuts. -/
theorem one_event_induction (b : AffineBasis (Fin 4) ℝ R3) (q : Frame) {E : Set ℝ}
    (he : E.Finite) (H : Set R3 → Sort*) (Good : Set R3 → Prop)
    (avoid : ∀ S, H S → Set ℝ) (hfin : ∀ S h, (avoid S h).Finite)
    (terminal : ∀ S, Marked b S → H S → (E ∩ height q '' S).Subsingleton → Good S)
    (cut : ∀ S, Marked b S → ∀ h : H S, ∀ c, c ∉ E → c ∉ avoid S h → ∀ C : FlatCut q c S,
      (∀ i, Nonempty (H (C.child i))) ∧ ((∀ i, Good (C.child i)) → Good S)) :
    ∀ S, Marked b S → H S → Good S := by
  classical
  let _ := he.fintype
  obtain ⟨bands,ho,hn,hd,hb⟩ := separating_bands he
  let avoid' (S : Set R3) (h : H S) := E ∪ avoid S h
  apply flat_cut_induction b q bands ho hn hd H Good avoid' (fun S h => he.union (hfin S h))
  · exact fun S hm h hz => terminal S hm h (one_event_of_empty_probes hb hm.connected.isPreconnected hz)
  · exact fun S hm h c _ ha => cut S hm h c (fun hc => ha (Or.inl hc)) (fun hc => ha (Or.inr hc))

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
