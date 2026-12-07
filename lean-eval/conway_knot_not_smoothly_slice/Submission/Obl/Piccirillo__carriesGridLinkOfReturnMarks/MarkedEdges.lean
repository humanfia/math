import Submission.Lib.GridReturnMarks
import Submission.Obl.Piccirillo__carriesGridLinkOfReturnMarks.Orientation
import Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary.Polygon
import Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid.EdgePaths

namespace Submission.Obl.Piccirillo__carriesGridLinkOfReturnMarks

open Set LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.RectangularDiagrams Submission.Lib.GridReturnMarks
open Submission.Lib.OrientedBraidClosure Submission.Lib.OrientedPolygonMoves
open Submission.Lib.BraidCircuits
open Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary
open Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid

private theorem lineMap_coordinates (x y z X Y Z t : ℝ) :
    AffineMap.lineMap (mkR3 x y z) (mkR3 X Y Z) t =
      mkR3 (t * (X-x) + x) (t * (Y-y) + y) (t * (Z-z) + z) := by
  rw [AffineMap.lineMap_apply_module']
  ext i
  fin_cases i <;> simp [mkR3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

private theorem visits_edge (P : PLKnot) {pre post : List R3} {a b : R3}
    (he : P.vertices = pre ++ a :: b :: post) :
    VisitsInOrder (loop P) (fun k => AffineMap.lineMap a b (quarter k)) := by
  have hnext : pre.length + 1 < P.vertices.length := by simp [he]
  let i : Fin P.vertices.length := ⟨pre.length, by omega⟩
  have edge : polygonEdge P i = (a, b) := by
    unfold polygonEdge nextVertex
    simp only [i, Nat.mod_eq_of_lt hnext]
    simp only [he, List.getElem_append_right (Nat.le_refl _),
      List.getElem_append_right (Nat.le_succ _), show pre.length.succ - pre.length = 1 by omega, Nat.sub_self,
      List.getElem_cons_zero, List.getElem_cons_succ]
  have hn : (0 : ℝ) < P.vertices.length := Nat.cast_pos.mpr (by omega)
  have hq (k : Fin 3) : quarter k ∈ Ico (0 : ℝ) 1 := by
    fin_cases k <;> norm_num [quarter]
  refine ⟨fun k => (pre.length + quarter k) / P.vertices.length, ?_, ?_, ?_⟩
  · intro k l hkl
    have h : (k.val : ℝ) < l.val := by exact_mod_cast hkl
    apply (div_lt_div_iff_of_pos_right hn).2
    dsimp [quarter]
    linarith
  · intro k
    refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) (hq k).1) hn.le,
      (div_lt_one hn).2 ?_⟩
    have h : (pre.length : ℝ) + 1 < P.vertices.length := by exact_mod_cast hnext
    linarith [(hq k).2]
  · intro k
    let t : unitInterval := ⟨quarter k, (hq k).1, (hq k).2.le⟩
    rw [loop, div_mul_cancel₀ _ hn.ne']
    exact (pl_on_side P i t).trans (by rw [edge, Path.segment_apply])

/-- Locate an upward return edge in an actual circuit, with the slot at the
bottom of the pass. In the empty word the circuit is a unit-depth rectangle. -/
theorem reading_visits (G : Grid) {P : PLKnot} {s : Fin G.diagram.strands}
    (hs : P.vertices = vertices G.diagram s) :
    ∃ i : Fin G.index, VisitsInOrder (loop P) (fun k => (reading G).mark (i,k)) := by
  let depth : ℝ := (max 1 G.diagram.word.length : ℕ)
  have edge : ∃ (i : Fin G.index) (pre post : List R3),
      P.vertices = pre ++ mkR3 ((i.val : ℝ) + 1) 0 (-depth) ::
        mkR3 ((i.val : ℝ) + 1) 100 (-depth) :: post := by
    by_cases hw : G.diagram.word = []
    · refine ⟨s, [mkR3 ((s.val : ℝ) + 1) 0 0], [mkR3 ((s.val : ℝ) + 1) 100 0], ?_⟩
      simp [hs, vertices, hw, depth]
    · let p := traversalPerm G.diagram G.diagram_valid
      have hmem : s ∈ orbitStrands p s := mem_orbitStrands_iff.mpr (.refl _ _)
      obtain ⟨left, right, splitCycle⟩ := List.append_of_mem hmem
      let point := fun e : ClosureEdge => e.point G.diagram.word.length 0
      let j := p s
      refine ⟨j, left.flatMap (passVertices G.diagram) ++
        (boxEdges G.diagram.word 0 (s.val+1)).map point,
        mkR3 ((j.val : ℝ) + 1) 100 0 :: right.flatMap (passVertices G.diagram), ?_⟩
      have hend : Submission.Lib.BraidLee.endPos G.diagram.word (s.val + 1) = j.val + 1 :=
        Submission.Lib.BraidBands.endPos_eq_perm G.diagram_valid.1 _ G.diagram_valid.2 s
      have hlen : 1 ≤ G.diagram.word.length := List.length_pos_iff.mpr hw
      rw [hs, vertices_eq_passes G.diagram_valid hw, splitCycle, List.flatMap_append,
        List.flatMap_cons]
      simp only [passVertices, passEdges_vertices, passEdges, hend, List.map_append,
        List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
        ClosureEdge.point, Nat.cast_add, Nat.cast_one, point, depth, max_eq_right hlen]
      simp
  obtain ⟨i, pre, post, he⟩ := edge
  refine ⟨i, ?_⟩
  convert visits_edge P he using 2 with k
  simp [lineMap_coordinates, reading, depth, mul_comm]

/-- Choose the least column of the marked row's cycle. Its block list contains
the row's two ground vertices consecutively, in the X-to-O direction. -/
theorem spatial_visits (G : Grid) (i : Fin G.index) :
    ∃ Q ∈ G.link, VisitsInOrder (loop Q) (fun k => (spatial G).mark (i,k)) := by
  classical
  let r := cutRow G i
  let c := G.xRow.symm r
  let cycle := (orbitStrands G.next c).toFinset
  have memCycle (d : G.Slot) : d ∈ cycle ↔ G.next.SameCycle c d :=
    List.mem_toFinset.trans mem_orbitStrands_iff
  have hne : cycle.Nonempty := ⟨c, (memCycle c).mpr (.refl _ _)⟩
  let j := cycle.min' hne
  have hj := (memCycle j).mp (cycle.min'_mem hne)
  obtain ⟨left, right, splitCycle⟩ := List.append_of_mem (mem_orbitStrands_iff.mpr hj.symm)
  let vs := (orbitStrands G.next j).flatMap G.corners
  have hv : vs = left.flatMap G.corners ++ (G.corners c ++ right.flatMap G.corners) := by
    simp only [vs, splitCycle, List.flatMap_append, List.flatMap_cons]
  have hlen : 3 ≤ vs.length := by simp [hv, Grid.corners]; omega
  let Q : PLKnot := ⟨vs, hlen⟩
  refine ⟨Q, ⟨j, ?_, rfl⟩, ?_⟩
  · intro d hd
    exact cycle.min'_le d ((memCycle d).mpr (hj.trans (mem_orbitStrands_iff.mp hd)))
  · have ordered := visits_edge Q (pre := left.flatMap G.corners)
        (show Q.vertices = left.flatMap G.corners ++
          mkR3 (G.xRow c).val 0 (-(c.val : ℝ)) ::
          mkR3 (G.xRow c).val 0 (-((G.next c).val : ℝ)) ::
          _ from hv)
    convert ordered using 2 with k
    simp [lineMap_coordinates, spatial, Grid.next, c, r]
    congr 1
    ring

end Submission.Obl.Piccirillo__carriesGridLinkOfReturnMarks
