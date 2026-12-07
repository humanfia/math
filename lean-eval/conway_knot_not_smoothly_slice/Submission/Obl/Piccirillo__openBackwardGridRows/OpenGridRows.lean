import Submission.Obl.Piccirillo__openBackwardGridRows.OpeningEndpoints

namespace Submission.Obl.Piccirillo__openBackwardGridRows

open Set LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.RectangularDiagrams Submission.Lib.GridReturnMarks Submission.Lib.OrientedPolygonMoves

noncomputable section

variable (G : Grid)

private theorem cut_columns (i : Fin G.index) :
    (G.oRow.symm (cutRow G i)).val < (G.xRow.symm (cutRow G i)).val := by
  let r := cutRow G i
  have hr : r ∈ G.active 0 := (G.active 0).orderEmbOfFin_mem rfl i
  have hn : (G.xRow.symm r).val ≠ (G.oRow.symm r).val := fun e => G.columns_ne r (Fin.ext e)
  simp only [Grid.active, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  change (G.oRow.symm r).val < (G.xRow.symm r).val
  split at hr <;> omega

private def markEdge (k : Fin G.index × Fin 3) : OpeningEdge G :=
  (G.xRow.symm (cutRow G k.1),.inl ⟨k.2.val + 2, by have := k.2.isLt; omega⟩)

private theorem markEdge_ends (k : Fin G.index × Fin 3) :
    openingPoint G 0 (markEdge G k) 0 = (spatial G).mark k ∧
    openingPoint G 1 (markEdge G k) 0 = (opened G).mark k := by
  obtain ⟨i,k⟩ := k
  have h := cut_columns G i
  fin_cases k <;> norm_num [markEdge,spatial,opened,openingPoint,rowPoint,rowSample,openingTime,
    openingHeight, rowFraction, bendHeight,openedTime,mix,Grid.next,quarter,rowX,h]

private theorem opening_loop_index (s : ℝ) (c : G.Slot) (i : Fin (openingEdges G c).length) :
    loop (openingPolygon G s c) ((i.val:ℝ)/(openingEdges G c).length) =
      openingPoint G s (openingEdges G c)[i.val] 0 := by
  have hn : (openingEdges G c).length ≠ 0 := by have := i.isLt; omega
  rw [loop,openingPolygon_length,div_mul_cancel₀ _ (by exact_mod_cast hn)]
  have e := labelled_curve_edge (openingPolygon G s c) (openingEdges G c) (openingPoint G s) rfl
    (openingEdges_follow G s c) (openingPoint_lineMap G s) i (by simp : (0:ℝ) ∈ Icc 0 1)
  simpa only [add_zero] using e

/-- Opening all backward rows is one fixed-subdivision motion; the three marks in
each row move at the clocks of subdivision vertices 2, 3 and 4. -/
theorem grid_row_opening : VertexMotion (spatial G) (opened G) := by
  classical
  let r := (Fintype.equivFin (OrbitRep G)).symm
  refine ⟨_,fun t i => openingPolygon G t.val (r i).val,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t i
    simp only [openingPolygon_length]
  · intro i k
    have hk : k.val < (openingEdges G (r i).val).length := by
      simpa only [openingPolygon_length] using k.isLt
    simpa only [openingPolygon, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk,Option.map_some,Option.getD_some] using
      openingPoint_continuous G (openingEdges G (r i).val)[k.val]
  · exact fun t i => openingPolygon_simple G t.property _
  · intro t i j hn
    exact openingPolygon_disjoint G t.property fun h => hn (r.injective (rep_eq_of_sameCycle G h))
  · change (⋃ i, (openingPolygon G 0 (r i).val).image) = _
    rw [r.surjective.iUnion_comp (fun l => (openingPolygon G 0 l.val).image), opening_family_image]
    simp only [opening_ground G 0 _ (Or.inl rfl)]
    exact (spatial_family_image G).symm
  · change (⋃ i, (openingPolygon G 1 (r i).val).image) = _
    rw [r.surjective.iUnion_comp (fun l => (openingPolygon G 1 l.val).image), opening_family_image]
    simp only [opening_final,opened]
  · intro k
    let e := markEdge G k
    obtain ⟨l,hl⟩ := rep_of_column G e.1
    obtain ⟨i,hi⟩ := r.surjective l
    have he : e ∈ openingEdges G (r i).val := (mem_openingEdges G).mpr (hi ▸ hl)
    obtain ⟨n,hn,hen⟩ := List.mem_iff_getElem.mp he
    let j : Fin (openingEdges G (r i).val).length := ⟨n,hn⟩
    refine ⟨i, (j.val:ℝ)/(openingEdges G (r i).val).length, ?_⟩
    change loop (openingPolygon G 0 (r i).val) _ = _ ∧ loop (openingPolygon G 1 (r i).val) _ = _
    rw [opening_loop_index G 0 _ j,opening_loop_index G 1 _ j]
    simpa only [j,hen] using markEdge_ends G k

end

end Submission.Obl.Piccirillo__openBackwardGridRows
