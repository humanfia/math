import Submission.Obl.Piccirillo__traceOfKirbyReductions.Frame

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.MarkedHandles Submission.Lib.KirbyIsotopy
open Submission.Lib.KirbyMeridians

noncomputable section

private theorem vertex_locus {p : Loop} {x : Point} (hx : x ∈ p) : x ∈ locus p := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
  have he : j < (edges p).length := by simpa [edges] using hj
  exact ⟨(edges p)[j],List.getElem_mem he,by
    have h : (edges p)[j].1 = p[j] := by simp [edges]
    rw [← h]; exact left_mem_segment ..⟩

theorem real_vertex_mem_loop {p : Loop} {x : Point} (hx : x ∈ p) : realPoint x ∈ loopImage p := by
  rw [loopImage_closure]
  exact subset_closure (mem_image_of_mem _ (vertex_locus hx))

/-- The piercing supplied by rational cancellation is never one of the original
vertices. This allows relative smoothing to fix a closed neighborhood of the
entire local crossing. -/
theorem piercing_off_vertices {r k g : Loop} (m : MeridianDisk r k g) (cancel : Cancels r k g) :
    m.center ∉ k.map realPoint ∧ m.center ∉ g.map realPoint := by
  let D := convexHull ℝ ({m.a,m.b,m.c} : Set R3)
  have hD : m.center ∈ D :=
    ((m.disk_inter_killed ▸ mem_singleton m.center) : m.center ∈ D ∩ loopImage k).1
  refine ⟨?_,?_⟩
  · obtain ⟨a,b,c,H,i,_,rim,ha,hb,hc,tr,⟨p,hp,he⟩,others,_⟩ := cancel
    have hz : H p = 0 := by
      have h : convexHull ℚ ({a,b,c} : Set Point) ⊆ H ⁻¹' {0} :=
        convexHull_min (by rintro _ (rfl | rfl | rfl) <;> assumption) ((convex_singleton 0).affine_preimage H)
      exact h hp
    have pnot : p ∉ k := by
      intro hpk
      obtain ⟨j,hj,hj'⟩ := List.mem_iff_getElem.mp hpk
      let idx : Fin (edges k).length := ⟨j,by simpa [edges] using hj⟩
      have head : (edges k)[idx].1 = p := by simpa [idx,edges] using hj'
      by_cases eq : idx = i
      · rw [eq] at head
        rw [head,hz,zero_mul] at tr
        exact lt_irrefl _ tr
      · exact Set.disjoint_left.mp (others idx eq) hp (head ▸ left_mem_segment ..)
    have redD : loopImage r ⊆ D := by
      rw [m.red]
      exact meridianRim_subset_hull m.a m.b m.c
    have vertD : realPoint '' ({a,b,c} : Set Point) ⊆ D := by
      rintro _ ⟨q,hq,rfl⟩
      apply redD
      rw [loopImage_closure,rim]
      apply subset_closure
      apply mem_image_of_mem
      exact vertex_locus (by simpa using hq)
    let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toLinearEquiv.toAffineEquiv.toAffineMap
    have realhp := mem_image_of_mem E (Submission.Lib.KirbyRealization.cast_mem_convexHull hp)
    rw [E.image_convexHull,image_image] at realhp
    have ph : realPoint p ∈ D := convexHull_min vertD (convex_convexHull ..) realhp
    have pk : realPoint p ∈ loopImage k := by
      rw [loopImage_closure]
      exact subset_closure ⟨p,⟨_,List.getElem_mem i.isLt,he⟩,rfl⟩
    have center : realPoint p ∈ ({m.center} : Set R3) := by
      rw [← m.disk_inter_killed]; exact ⟨ph,pk⟩
    change realPoint p = m.center at center
    rw [← center]
    rintro h
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp h
    apply pnot
    have eq' : q = p := by
      ext i
      have hh : (q i : ℝ) = (p i : ℝ) := congrArg (fun z : R3 => z i) eq
      exact_mod_cast hh
    rwa [← eq']
  · rintro h
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp h
    exact Set.disjoint_left.mp m.clearance hD (Or.inr (eq ▸ real_vertex_mem_loop hq))

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
