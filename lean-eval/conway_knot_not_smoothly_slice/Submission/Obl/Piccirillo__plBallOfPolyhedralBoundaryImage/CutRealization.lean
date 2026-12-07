-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CutRealization.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CutGraph

/-! Straight-line realization of the crossing graph on an affine level.
The graph fills the complete section and its segments meet only at shared nodes. -/

open Set Geometry LeanEval.KnotTheory Function
open Submission.Obl.Piccirillo__collarTriangulatedRegion (triangle_third_vertex)
open Submission.Lib.PolyhedralBoundaryTriangles (frontier_covered_by_triangles)

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

variable {B : Mesh} {l : R3 →ᵃ[ℝ] ℝ} {c : ℝ}

noncomputable def position (e : CutEdge B l c) : R3 := cutPoint l c e.lo e.hi
noncomputable def facet (e f : CutEdge B l c) := nodes e ∪ nodes f

theorem position_mem (e : CutEdge B l c) : position e ∈ convexHull ℝ (nodes e : Set R3) := by
  simpa only [position,nodes, Finset.coe_insert, Finset.coe_singleton, convexHull_pair] using cutPoint_mem e.below e.above

theorem position_height (e : CutEdge B l c) : l (position e) = c := height_cutPoint (e.below.trans e.above).ne

private theorem facet_lo {e f : CutEdge B l c} (he : f.lo = e.lo) :
    facet e f = {e.lo,e.hi,f.hi} := by
  ext x
  simp only [facet,nodes,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,he]
  tauto

private theorem facet_hi {e f : CutEdge B l c} (he : f.hi = e.hi) :
    facet e f = {e.lo,e.hi,f.lo} := by
  ext x
  simp only [facet,nodes,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,he]
  tauto

theorem facet_properties {e f : CutEdge B l c} (ha : (cutGraph B l c).Adj e f) :
    facet e f ∈ B.faces ∧ (facet e f).card = 3 ∧
      convexHull ℝ (facet e f : Set R3) ∩ l ⁻¹' {c} = segment ℝ (position e) (position f) := by
  classical
  rcases ha with ⟨he,hw⟩ | ⟨he,hw⟩
  · rw [facet_lo he]
    refine ⟨hw.2.2,Finset.card_triple_eq_three_iff.mpr ⟨e.ne,hw.1.symm,hw.2.1.symm⟩,?_⟩
    simpa only [Finset.coe_insert,Finset.coe_singleton,position,he] using
      triangle_cut_below e.below e.above f.above
  · rw [facet_hi he]
    refine ⟨hw.2.2,Finset.card_triple_eq_three_iff.mpr ⟨e.ne,hw.1.symm,hw.2.1.symm⟩,?_⟩
    simpa only [Finset.coe_insert,Finset.coe_singleton,position,he,Set.insert_comm] using
      triangle_cut_above e.above e.below f.below

/-- The two ends of a graph edge are all the mesh edges crossing its triangle. -/
private theorem endpoints {e f : CutEdge B l c} (ha : (cutGraph B l c).Adj e f)
    {a b : R3} (has : a ∈ facet e f) (hbs : b ∈ facet e f) (hal : l a < c) (hbl : c < l b) :
    (a = e.lo ∧ b = e.hi) ∨ (a = f.lo ∧ b = f.hi) := by
  rcases ha with ⟨he,hw⟩ | ⟨he,hw⟩
  · simp only [facet_lo he,Finset.mem_insert,Finset.mem_singleton] at has hbs
    have h₁ := e.above
    have h₂ := f.above
    have h₃ := e.below
    grind
  · simp only [facet_hi he,Finset.mem_insert,Finset.mem_singleton] at has hbs
    have h₁ := e.below
    have h₂ := f.below
    have h₃ := e.above
    grind

/-- A point in a finite face at a regular height forces vertices on both sides. -/
private theorem vertices_straddle {s : Finset R3} {x : R3} (hx : x ∈ convexHull ℝ (s : Set R3))
    (hl : l x = c) (hreg : ∀ v ∈ s, l v ≠ c) :
    (∃ a ∈ s, l a < c) ∧ ∃ b ∈ s, c < l b := by
  constructor
  · by_contra! h
    have hgt : (s : Set R3) ⊆ l ⁻¹' Ioi c := fun v hv => (h v hv).lt_of_ne (hreg v hv).symm
    exact (show c < l x from convexHull_min hgt ((convex_Ioi c).affine_preimage l) hx).ne hl.symm
  · by_contra! h
    have hlt : (s : Set R3) ⊆ l ⁻¹' Iio c := fun v hv => (h v hv).lt_of_ne (hreg v hv)
    exact (show l x < c from convexHull_min hlt ((convex_Iio c).affine_preimage l) hx).ne hl

theorem position_injective (hreg : Regular B l c) : Injective (position (B := B) (l := l) (c := c)) := by
  intro e f he
  let s := nodes e ∩ nodes f
  have hx : position e ∈ convexHull ℝ (s : Set R3) := by
    simpa only [s,Finset.coe_inter] using B.inter_subset_convexHull e.edge_face f.edge_face
      ⟨position_mem e,he ▸ position_mem f⟩
  obtain ⟨⟨a,ha,hal⟩,b,hb,hbl⟩ := vertices_straddle hx (position_height e)
    (fun v hv => hreg v (vertex_of_face e.edge_face (Finset.mem_inter.mp hv).1))
  simp only [s, nodes, Finset.mem_inter, Finset.mem_insert,Finset.mem_singleton] at ha hb
  have h₁ := e.above
  have h₂ := f.above
  have h₃ := e.below
  have h₄ := f.below
  exact CutEdge.ext' (by grind) (by grind)

/-- At a common point of two distinct realized graph edges the two graph edges
have a common endpoint and the point is its position. -/
theorem segment_intersection (hreg : Regular B l c) {e f u v : CutEdge B l c}
    (hef : (cutGraph B l c).Adj e f) (huv : (cutGraph B l c).Adj u v)
    (hd : ({e,f} : Set (CutEdge B l c)) ≠ {u,v}) {x : R3}
    (hx : x ∈ segment ℝ (position e) (position f)) (hy : x ∈ segment ℝ (position u) (position v)) :
    ∃ w, (w = e ∨ w = f) ∧ (w = u ∨ w = v) ∧ x = position w := by
  classical
  obtain ⟨h₁,hc₁,hx₁⟩ := facet_properties hef
  obtain ⟨h₂,hc₂,hx₂⟩ := facet_properties huv
  have hne : facet e f ≠ facet u v := by
    intro he
    apply hd
    have ends {a b k : CutEdge B l c} (hab : (cutGraph B l c).Adj a b)
        (hk : nodes k ⊆ facet a b) : k = a ∨ k = b :=
      (endpoints hab (hk (by simp [nodes])) (hk (by simp [nodes])) k.below k.above).imp
        (fun h => CutEdge.ext' h.1 h.2) (fun h => CutEdge.ext' h.1 h.2)
    ext k
    simp only [mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ends huv (he ▸ Finset.subset_union_left)
      · exact ends huv (he ▸ Finset.subset_union_right)
    · rintro (rfl | rfl)
      · exact ends hef (he.symm ▸ Finset.subset_union_left)
      · exact ends hef (he.symm ▸ Finset.subset_union_right)
  rw [← hx₁] at hx
  rw [← hx₂] at hy
  let s := facet e f ∩ facet u v
  have hxs : x ∈ convexHull ℝ (s : Set R3) := by
    simpa only [s,Finset.coe_inter] using B.inter_subset_convexHull h₁ h₂ ⟨hx.1,hy.1⟩
  have hs₁ : s ⊆ facet e f := Finset.inter_subset_left
  have hs₂ : s ⊆ facet u v := Finset.inter_subset_right
  obtain ⟨⟨a,ha,hal⟩,b,hb,hbl⟩ := vertices_straddle hxs hx.2 (fun z hz => hreg z (vertex_of_face h₁ (hs₁ hz)))
  have hab : a ≠ b := fun he => (hal.trans hbl).ne (congrArg l he)
  have hslt : s.card < (facet e f).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs₁,fun he => ?_⟩)
    exact hne (Finset.eq_of_subset_of_card_le (he ▸ hs₂) (hc₂.trans hc₁.symm).le)
  have hsp : s = {a,b} := (Finset.eq_of_subset_of_card_le
    (show {a,b} ⊆ s by simpa [Finset.insert_subset_iff] using And.intro ha hb) (by rw [Finset.card_pair hab]; omega)).symm
  have hxm : x ∈ segment ℝ a b := by simpa only [hsp,Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using hxs
  have hcut := cutPoint_unique (hal.trans hbl).ne hxm (c := c) hx.2
  obtain h | h := endpoints hef (hs₁ ha) (hs₁ hb) hal hbl
  · refine ⟨e,Or.inl rfl,?_,by simpa only [position,← h.1,← h.2] using hcut⟩
    exact (endpoints huv (hs₂ ha) (hs₂ hb) hal hbl).imp (fun z => CutEdge.ext' (h.1.symm.trans z.1) (h.2.symm.trans z.2))
      (fun z => CutEdge.ext' (h.1.symm.trans z.1) (h.2.symm.trans z.2))
  · refine ⟨f,Or.inr rfl,?_,by simpa only [position,← h.1,← h.2] using hcut⟩
    exact (endpoints huv (hs₂ ha) (hs₂ hb) hal hbl).imp (fun z => CutEdge.ext' (h.1.symm.trans z.1) (h.2.symm.trans z.2))
      (fun z => CutEdge.ext' (h.1.symm.trans z.1) (h.2.symm.trans z.2))

/-- A marked triangular face meeting a regular level is recovered from its
two crossing edges, together with the complete segment at that level. -/
theorem triangle_crossing_facet (hreg : Regular B l c) {s : Finset R3} (hs : s ∈ B.faces)
    (hcard : s.card = 3) {x : R3} (hxs : x ∈ convexHull ℝ (s : Set R3)) (hl : l x = c) :
    ∃ e f : CutEdge B l c, (cutGraph B l c).Adj e f ∧ facet e f = s ∧
      x ∈ segment ℝ (position e) (position f) := by
  classical
  obtain ⟨⟨a,ha,hal⟩,b,hb',hbl⟩ := vertices_straddle hxs hl (fun v hv => hreg v (vertex_of_face hs hv))
  have hab : a ≠ b := fun he => (hal.trans hbl).ne (congrArg l he)
  obtain ⟨v,hva,hvb,hev⟩ := triangle_third_vertex hcard hab ha hb'
  let w : thirds B a b := ⟨v,hva,hvb,hev ▸ hs⟩
  let e : CutEdge B l c := ⟨a,b,hal,hbl,⟨v,w.2⟩⟩
  let f := nextEdge hreg e w
  have hAdj := nextEdge_adj hreg e w
  have heq : facet e f = s := by
    rw [hev]
    unfold f nextEdge
    split
    · exact facet_hi rfl
    · exact facet_lo rfl
  refine ⟨e,f,hAdj,heq,?_⟩
  rw [← (facet_properties hAdj).2.2,heq]
  exact ⟨hxs,hl⟩

/-- The section of the whole boundary is precisely the union of the crossing graph's segments. -/
theorem mesh_slice_iff (hT : SurfaceTriangles B) (hreg : Regular B l c) (x : R3) :
    x ∈ B.space ∧ l x = c ↔
      ∃ e f : CutEdge B l c, (cutGraph B l c).Adj e f ∧ x ∈ segment ℝ (position e) (position f) := by
  classical
  constructor
  · rintro ⟨hx,hl⟩
    obtain ⟨s,hs,hcard,hxs⟩ := hT.cover x hx
    obtain ⟨e,f,hef,_,hseg⟩ := triangle_crossing_facet hreg hs hcard hxs hl
    exact ⟨e,f,hef,hseg⟩
  · rintro ⟨e,f,hef,hx⟩
    obtain ⟨hf,_,he⟩ := facet_properties hef
    rw [← he] at hx
    exact ⟨B.convexHull_subset_space hf hx.1,hx.2⟩

theorem frontier_slice_iff {D : Set R3} (hr : closure (interior D) = D) (hB : B.faces.Finite)
    (hb : B.space = frontier D) (hreg : Regular B l c) (x : R3) :
    x ∈ frontier D ∧ l x = c ↔
      ∃ e f : CutEdge B l c, (cutGraph B l c).Adj e f ∧ x ∈ segment ℝ (position e) (position f) := by
  simpa only [← hb] using mesh_slice_iff (surfaceTriangles_of_frontier hr B hB hb) hreg x

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
