import Submission.Obl.Piccirillo__rectangularLinkOfGridReading.GridEdges
import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.RealFrames

namespace Submission.Obl.Piccirillo__rectangularLinkOfGridReading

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
    plCurve (spatialPolygon G c).vertices (i.val + u) = gridPoint G ((gridEdges G c)[i.val]) u := by
  let P := spatialPolygon G c
  let es := gridEdges G c
  have hP : P.vertices = es.map (fun e => gridPoint G e 0) := (gridEdges_vertices G c).symm
  have hlen : P.vertices.length = es.length := by rw [hP, List.length_map]
  have hlarge : 1 < es.length := by have := P.three_le; omega
  let : NeZero es.length := ⟨by omega⟩
  have hrot : P.vertices.rotate 1 = es.map (fun e => gridPoint G e 1) := by
    have he := gridEdges_follow G c
    change _ :: es.map _ = es.map _ ++ [_] at he
    rw [hP]
    generalize es = ls at he ⊢
    cases ls with
    | nil => rfl
    | cons e ls =>
      have ⟨hstart,hend⟩ := List.cons.inj he
      rw [hstart] at hend
      simpa using hend.symm
  have hie : i.val < es.length := i.isLt
  have hs : coord P (i : Fin es.length) = gridPoint G es[i.val] 0 := by
    simp [coord, hP, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hie]
  have hf : coord P ((i : Fin es.length)+1) = gridPoint G es[i.val] 1 := by
    have h := congrArg (fun l : List R3 => l[i.val]?) hrot
    have hi : i.val < P.vertices.length := hlen.symm ▸ hie
    have hn : 0 < P.vertices.length := by omega
    have hmod := Nat.mod_lt (i.val + 1) hn
    simp only [List.getElem?_rotate hi, List.getElem?_map, List.getElem?_eq_getElem hie,
      Option.map_some, List.getElem?_eq_getElem hmod, Option.some.injEq] at h
    change P.vertices.getD ((i.val + 1 % es.length) % es.length) 0 = _
    rw [Nat.mod_eq_of_lt hlarge, congrArg ((i.val + 1) % ·) hlen.symm, List.getD_eq_getElem _ _ hmod]
    exact h
  rw [← gridPoint_lineMap, ← hs, ← hf]
  exact clock_edge hlen i hu

theorem spatialPolygon_on_edge (c : G.Slot) {t : ℝ}
    (ht : t ∈ Ico 0 ((spatialPolygon G c).vertices.length : ℝ)) :
    ∃ i : Fin (gridEdges G c).length, ∃ u ∈ Ico (0:ℝ) 1,
      t = i.val + u ∧ plCurve (spatialPolygon G c).vertices t = gridPoint G (gridEdges G c)[i.val] u := by
  have hlen : (gridEdges G c).length = (spatialPolygon G c).vertices.length := by
    simpa only [List.length_map, spatialPolygon] using congrArg List.length (gridEdges_vertices G c)
  let i : Fin (gridEdges G c).length := ⟨⌊t⌋₊, hlen ▸ (Nat.floor_lt ht.1).mpr ht.2⟩
  have hfrac : t-i.val ∈ Ico (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le ht.1), by dsimp [i]; linarith [Nat.lt_floor_add_one t]⟩
  refine ⟨i, _, hfrac, by simp, ?_⟩
  simpa using grid_curve_edge G c i (Ico_subset_Icc_self hfrac)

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

end Submission.Obl.Piccirillo__rectangularLinkOfGridReading
