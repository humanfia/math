import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.AxesTransport
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.PolygonReadings
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.DirectedRefinement

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes

open scoped PolygonReading

open LeanEval.KnotTheory Set AffineMap
open Submission.Lib.RectangularDiagrams Submission.Lib.OrientedPolygonMoves Submission.Lib.BraidCircuits
open Submission.Obl.Piccirillo__openBackwardGridRows (OrbitRep rep_of_column labelled_curve_edge)

variable (G : Grid)

private theorem piece_index (e : Edge G) :
    ∃ (r : OrbitRep G) (i : Fin (edges G r.val).length), (edges G r.val)[i.val] = e := by
  obtain ⟨r,hr⟩ := rep_of_column G e.1
  have he : e ∈ edges G r.val := by
    apply List.mem_flatMap.mpr
    refine ⟨e.1,mem_orbitStrands_iff.mpr hr,?_⟩
    obtain ⟨c,k⟩ := e
    cases k <;> simp [block]
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp he
  exact ⟨r,⟨i,hi⟩,ei⟩

private theorem mark_third (v : Label G) (k : Fin 3) :
    ∃ e : Edge G, mark G e = v ∧ third e.2 = k.val := by
  cases v with
  | inl r =>
    let c := G.xRow.symm r
    fin_cases k
    · exact ⟨(c,.rowEnd),congrArg Sum.inl (G.xRow.apply_symm_apply _),rfl⟩
    · exact ⟨(c,.down),congrArg Sum.inl (G.xRow.apply_symm_apply _),rfl⟩
    · exact ⟨(c,.columnStart),congrArg Sum.inl (G.xRow.apply_symm_apply _),rfl⟩
  | inr c =>
    fin_cases k
    · exact ⟨(G.next.symm c,.columnEnd),congrArg Sum.inr (G.next.apply_symm_apply _),rfl⟩
    · exact ⟨(G.next.symm c,.up),congrArg Sum.inr (G.next.apply_symm_apply _),rfl⟩
    · exact ⟨(c,.rowStart),rfl,rfl⟩

variable (h : R3 →L[ℝ] ℝ) (neg : h depthAxis < 0)
  (corners : InjOn h (range (corner G))) (sep : InjOn h (vertexSet (stage G 1)))

private noncomputable def axesAt : CycleMovie (Label G) :=
  {model G with
    height := h
    transverse := neg.ne
    stationary := fun _ _ => rfl
    sloped := fun v e => (model G).sloped v (congrArg (model G).height
      (corners (mem_range_self _) (mem_range_self _) e)) }

private noncomputable def presentation : PolygonStages (OrbitRep G) :=
  PolygonStages.stationaryFamily (fun r => poly G 1 r.val)
    (fun r => poly_simple G (by simp) r.val)
    (fun _ _ => poly_disjoint G (by simp)) h neg.ne sep

private noncomputable def label (v : (presentation G h neg sep).Vertex) : Edge G :=
  (edges G v.1.val)[v.2.val]'(v.2.isLt.trans_eq (poly_length G 1 _))

private theorem edge_formula (v : (presentation G h neg sep).Vertex) {s : ℝ} (hs : s ∈ Icc 0 1) :
    (presentation G h neg sep).cycles.edge 0 v s =
      (model G).edge 1 (mark G (label G h neg sep v)) (markTime (label G h neg sep v).2 s) := by
  let r := v.1
  let i : Fin (edges G r.val).length := ⟨v.2.val,v.2.isLt.trans_eq (poly_length G 1 _)⟩
  have u := labelled_curve_edge (poly G 1 r.val) (edges G r.val) (point G 1) rfl (follows_edges G 1 r.val)
    (point_linear G 1) i hs
  exact ((presentation G h neg sep).edge_poly 0 v hs).trans (u.trans (lineMap_apply_one ..))

private theorem all_labels : Function.Surjective (label G h neg sep) := by
  intro e
  obtain ⟨r,i,hi⟩ := piece_index G e
  exact ⟨⟨r,i.val,i.isLt.trans_eq (poly_length G 1 _).symm⟩,hi⟩

private theorem markTime_Ico (k : Piece) {s : ℝ} (hs : s ∈ Ico 0 1) : markTime k s ∈ Ico 0 1 := by
  cases k <;> constructor <;> norm_num [markTime,third] <;> linarith [hs.1,hs.2]

private theorem axes_refinement :
    DirectedRefinement (presentation G h neg sep).cycles (axesAt G h neg corners) 0 1 := by
  let F := presentation G h neg sep
  constructor
  · apply le_antisymm
    · rintro _ ⟨⟨v,s⟩,rfl⟩
      let e := label G h neg sep v
      exact ⟨(mark G e,⟨markTime e.2 s.val,markTime_Ico _ s.property⟩),
        (edge_formula G h neg sep v (Ico_subset_Icc_self s.property)).symm⟩
    · rintro _ ⟨⟨w,s⟩,rfl⟩
      have decomp : ∃ (k : Fin 3) (u : Ico (0:ℝ) 1), (k.val + u.val)/3 = s.val := by
        have lo := s.property.1
        have hi := s.property.2
        by_cases a : 3*s.val<1
        · exact ⟨0,⟨3*s.val,by constructor <;> linarith⟩,by norm_num⟩
        by_cases b : 3*s.val<2
        · exact ⟨1,⟨3*s.val-1,by constructor <;> linarith⟩,by norm_num⟩
        · exact ⟨2,⟨3*s.val-2,by constructor <;> linarith⟩,by norm_num⟩
      obtain ⟨k,u,clock⟩ := decomp
      obtain ⟨e,markEq,thirdEq⟩ := mark_third G w k
      obtain ⟨v,ev⟩ := all_labels G h neg sep e
      refine ⟨(v,u),?_⟩
      have atTime : markTime e.2 u.val = s.val := by simpa [markTime,thirdEq] using clock
      change (presentation G h neg sep).cycles.edge 0 v u.val = (model G).edge 1 w s.val
      rw [edge_formula G h neg sep v (Ico_subset_Icc_self u.property),ev,markEq,atTime]
  · intro v
    let e := label G h neg sep v
    have atEnd : markTime e.2 1 ∈ Icc 0 1 := by cases e.2 <;> norm_num [markTime,third]
    have before : markTime e.2 0 < markTime e.2 1 := by unfold markTime; linarith
    refine ⟨mark G e,_,Ico_subset_Icc_self (markTime_Ico _ (left_mem_Ico.mpr zero_lt_one)),
      _,atEnd,before,?_,?_⟩
    · simpa only [axesAt,e,CycleMovie.edge,lineMap_apply_zero] using edge_formula G h neg sep v (left_mem_Icc.mpr zero_le_one)
    · simpa only [axesAt,e,CycleMovie.edge,lineMap_apply_one] using edge_formula G h neg sep v (right_mem_Icc.mpr zero_le_one)

/-- The end polygon on each original grid mark has three edges. Their
clock parameters cover its straight mark interval in the positive order. -/
theorem endpoint_reading (inv : DirectionInvariant) :
    ∃ A : PolygonReading (stage G 1), ((ruler G).frame 1).Compatible A.frame := by
  classical
  let X := range (corner G)
  let S := vertexSet (stage G 1)
  obtain ⟨h,neg,hh⟩ := exists_negative_height
    ((finite_range (corner G)).union (finite_vertices (stage_link G (by simp : (1:ℝ) ∈ Icc 0 1)).1)).countable
  let F := presentation G h neg (hh.mono (subset_union_right (s := X) (t := S)))
  let K := axesAt G h neg (hh.mono (subset_union_left (s := X) (t := S)))
  have re := axes_refinement G h neg (hh.mono (subset_union_left (s := X) (t := S)))
    (hh.mono (subset_union_right (s := X) (t := S)))
  obtain ⟨r,q,planes⟩ := exists_common_rulers F.cycles K
  obtain ⟨r₀,_⟩ := rep_of_column G ⟨0,G.size.2⟩
  let : Nonempty (OrbitRep G) := ⟨r₀⟩
  let : Nonempty F.Vertex := F.has_vertex
  let A : PolygonReading (stage G 1) := ⟨OrbitRep G,F,inferInstance,inferInstance,0,rfl,neg,r⟩
  have mid : A.frame.Compatible (q.frame 1) := (re.sectionMatch r q rfl planes).fine_grids
  have initial := inv _ ((ruler G).frame 1) (q.frame 1) rfl rfl (by change (-1:ℝ)<0; norm_num) neg
  exact ⟨A,initial.trans mid.symm⟩

theorem moves_of_direction_invariance (inv : DirectionInvariant) (H : Grid)
    (chain : Relation.EqvGen Step G.link H.link) : Relation.EqvGen Move G H := by
  refine frozen_of_odd_samplings G ?_ H chain
  intro U V steps
  obtain ⟨A,ha⟩ := endpoint_reading U inv
  obtain ⟨B,hb⟩ := endpoint_reading V inv
  obtain ⟨ε,ep,go⟩ := (ha.trans (PolygonReading.of_polygon_moves inv steps A B)).trans hb.symm
  obtain ⟨n,small⟩ := exists_nat_one_div_lt ep
  refine ⟨n+1,n+1,go _ (lt_of_le_of_lt ?_ small) true⟩
  apply one_div_le_one_div_of_le (by positivity)
  change (n:ℝ)+1 ≤ ((2*(n+1)+1:ℕ):ℝ)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes
