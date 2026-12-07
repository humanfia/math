import Submission.Lib.KirbyMeridians.Meridian

namespace Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.MarkedHandles
open Submission.Lib.KirbyIsotopy Submission.Lib.KirbyMeridians

theorem triangle_rim_hull (a b c : R3) :
    convexHull ℝ (segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a) =
      convexHull ℝ ({a,b,c} : Set R3) := by
  let D := convexHull ℝ ({a,b,c} : Set R3)
  have ha : a ∈ D := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ D := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ D := subset_convexHull ℝ _ (by simp)
  have cv : Convex ℝ D := convex_convexHull ..
  refine Subset.antisymm (convexHull_min ?_ cv) (convexHull_mono ?_)
  · exact union_subset (union_subset (cv.segment_subset ha hb) (cv.segment_subset hb hc)) (cv.segment_subset hc ha)
  · rintro x (rfl | rfl | rfl)
    · exact Or.inl (Or.inl (left_mem_segment ..))
    · exact Or.inl (Or.inr (left_mem_segment ..))
    · exact Or.inr (left_mem_segment ..)

private theorem edge_from_vertex {p : Loop} {x : Point} (hx : x ∈ p) :
    ∃ i : Fin (edges p).length, (edges p)[i].1 = x := by
  have he : (edges p).map Prod.fst = p := List.map_fst_zip (by simp)
  obtain ⟨e,he',hx'⟩ := List.mem_map.mp (he ▸ hx)
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp he'
  exact ⟨⟨j,hj⟩,hx'⟩

/-- No vertex of either attaching polygon lies in the actual meridian disk.
The condition on the distinguished edge excludes both endpoints. -/
theorem vertices_off_meridian {r b g : Loop} (cancel : Cancels r b g) :
    ∀ x ∈ b ++ g, realPoint x ∉ convexHull ℝ (loopImage r) := by
  obtain ⟨a,c,d,H,i,_,hr,ha,hc,hd,hcross,_,hother,hgreen⟩ := cancel
  have er : edges [a,c,d] = [(a,c),(c,d),(d,a)] := rfl
  have rim : loopImage r = segment ℝ (realPoint a) (realPoint c) ∪
      segment ℝ (realPoint c) (realPoint d) ∪ segment ℝ (realPoint d) (realPoint a) := by
    rw [loopImage_closure,hr,← loopImage_closure,loopImage_carrier,er]
    ext
    simp [realCarrier,or_and_right,exists_or,or_assoc]
  rw [rim,triangle_rim_hull, ← show realPoint '' ({a,c,d} : Set Point) =
    {realPoint a,realPoint c,realPoint d} by simp]
  intro x hx hh
  obtain ⟨q,hq,hqD,_⟩ := rational_intersection (S := ∅) (left_mem_segment ℝ (realPoint x) (realPoint x))
    hh (by simp)
  have eq : q = x := by simpa using hq
  subst q
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨j,he⟩ := edge_from_vertex h
    by_cases eq : j = i
    · subst j
      have hz : ∀ y ∈ convexHull ℚ ({a,c,d} : Set Point), H y = 0 := by
        apply convexHull_min (t := H ⁻¹' {0}) _ ((convex_singleton 0).affine_preimage H)
        rintro y (rfl | rfl | rfl) <;> assumption
      have e := hz _ hqD
      rw [← he] at e
      exact (left_ne_zero_of_mul (ne_of_lt hcross)) e
    · apply Set.disjoint_left.mp (hother j eq) hqD
      rw [← he]
      exact left_mem_segment ..
  · obtain ⟨j,he⟩ := edge_from_vertex h
    apply Set.disjoint_left.mp hgreen hqD
    exact ⟨_,List.getElem_mem j.isLt,he ▸ left_mem_segment ℚ _ _⟩

end Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation
