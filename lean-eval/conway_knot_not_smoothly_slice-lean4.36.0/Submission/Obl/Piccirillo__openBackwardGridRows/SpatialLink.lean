import Submission.Obl.Piccirillo__openBackwardGridRows.GridEdges
import Submission.Obl.Piccirillo__openBackwardGridRows.LabelledEdges

namespace Submission.Obl.Piccirillo__openBackwardGridRows

open LeanEval.KnotTheory Set
open Submission.Lib.RectangularDiagrams Submission.Lib.OrientedPolygonMoves Submission.Lib.BraidCircuits
open Submission.Obl.Piccirillo__reducesOfPolygonalPictures (clock_edge coord)
open Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid (Follows)

noncomputable section

variable (G : Grid)

/-- Any starting column gives a polygon, before selecting the least representative. -/
def spatialPolygon (c : G.Slot) : PLKnot where
  vertices := (orbitStrands G.next c).flatMap G.corners
  three_le := by
    have hc : c ∈ orbitStrands G.next c := mem_orbitStrands_iff.mpr (.refl _ _)
    have hne := List.ne_nil_of_mem hc
    cases he : orbitStrands G.next c with
    | nil => exact (hne he).elim
    | cons _ _ => simp [Grid.corners]

theorem grid_curve_edge (c : G.Slot) (i : Fin (gridEdges G c).length)
    {u : ℝ} (hu : u ∈ Icc 0 1) :
    plCurve (spatialPolygon G c).vertices (i.val + u) = gridPoint G ((gridEdges G c)[i.val]) u :=
  labelled_curve_edge _ _ _ (gridEdges_vertices G c).symm (gridEdges_follow G c)
    (gridPoint_lineMap G) i hu

theorem spatialPolygon_on_edge (c : G.Slot) {t : ℝ}
    (ht : t ∈ Ico 0 ((spatialPolygon G c).vertices.length : ℝ)) :
    ∃ i : Fin (gridEdges G c).length, ∃ u ∈ Ico (0:ℝ) 1,
      t = i.val + u ∧ plCurve (spatialPolygon G c).vertices t = gridPoint G (gridEdges G c)[i.val] u :=
  labelled_on_edge _ _ _ (gridEdges_vertices G c).symm (gridEdges_follow G c)
    (gridPoint_lineMap G) ht

theorem spatialPolygon_simple (c : G.Slot) : (spatialPolygon G c).IsSimple := by
  intro s t hs ht h
  obtain ⟨i,u,hu,hsi,hi⟩ := spatialPolygon_on_edge G c hs
  obtain ⟨j,v,hv,htj,hj⟩ := spatialPolygon_on_edge G c ht
  obtain ⟨hij,huv⟩ := gridPoint_injective G hu hv (hi.symm.trans (h.trans hj))
  rw [hsi, htj, (gridEdges_nodup G c).getElem_inj_iff.mp hij, huv]

theorem spatialPolygon_disjoint {c d : G.Slot} (h : ¬G.next.SameCycle c d) :
    Disjoint (spatialPolygon G c).image (spatialPolygon G d).image := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,hst⟩
  obtain ⟨i,u,hu,_,hi⟩ := spatialPolygon_on_edge G c hs
  obtain ⟨j,v,hv,_,hj⟩ := spatialPolygon_on_edge G d ht
  have heq := (gridPoint_injective G hu hv (hi.symm.trans (hst.symm.trans hj))).1
  have hci := mem_gridEdges_orbit G (List.getElem_mem i.isLt)
  have hdj := mem_gridEdges_orbit G (List.getElem_mem j.isLt)
  exact h (hci.trans (heq ▸ hdj.symm))

private theorem eq_spatialPolygon {c : G.Slot} {P : PLKnot}
    (h : P.vertices = (orbitStrands G.next c).flatMap G.corners) : P = spatialPolygon G c := by
  cases P
  cases h
  rfl

/-- The four half-open edges of each block embed, and different column cycles are disjoint. -/
theorem spatialGrid_isLink : IsLink G.link := by
  refine ⟨(Set.finite_range (spatialPolygon G)).subset ?_, ?_, ?_⟩
  · rintro P ⟨c,_,hP⟩
    exact ⟨c, (eq_spatialPolygon G hP).symm⟩
  · rintro P ⟨c,_,hP⟩
    exact eq_spatialPolygon G hP ▸ spatialPolygon_simple G c
  · rintro P ⟨c,hc,hP⟩ Q ⟨d,hd,hQ⟩ hne
    rw [eq_spatialPolygon G hP, eq_spatialPolygon G hQ]
    apply spatialPolygon_disjoint
    intro h
    obtain rfl := le_antisymm (hc d (mem_orbitStrands_iff.mpr h))
      (hd c (mem_orbitStrands_iff.mpr h.symm))
    exact hne ((eq_spatialPolygon G hP).trans (eq_spatialPolygon G hQ).symm)

end

end Submission.Obl.Piccirillo__openBackwardGridRows
