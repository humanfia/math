import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.AxesPolygons
import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap.Presentations

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes

open Set AffineMap LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.RectangularDiagrams Submission.Lib.OrientedPolygonMoves
open Submission.Lib.OrientedBraidClosure
open Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap (WalkMap subdivideEdge knot_ext)
open Submission.Obl.Piccirillo__openBackwardGridRows (spatialPolygon spatialGrid_isLink Part gridPoint gridPoint_lineMap)

noncomputable section

private theorem split_two_edges (a b c d e : R3) {p q : R3}
    (hp : p ∈ openSegment ℝ a b) (hq : q ∈ openSegment ℝ c d) :
    WalkMap id [a,b,c,d] e [a,p,b,c,q,d] := by
  have cd : WalkMap id [c,d] e [c,q,d] :=
    WalkMap.append (v' := [d]) (subdivideEdge hq) (WalkMap.ident [d] e)
  have bcd : WalkMap id [b,c,d] e [b,c,q,d] :=
    WalkMap.append (v' := [c,d]) (WalkMap.ident [b] c) cd
  exact WalkMap.append (v' := [b,c,d]) (subdivideEdge hp) bcd

variable (G : Grid)

private theorem block_walk (c : G.Slot) (e : R3) :
    WalkMap id (G.corners c) e ((block G c).map (fun k => point G 0 k 0)) := by
  let p (j : Part) := gridPoint G (c,j)
  have middle (j : Part) : p j (1/2) ∈ openSegment ℝ (p j 0) (p j 1) := by
    rw [openSegment_eq_image_lineMap]
    exact ⟨1/2,by constructor <;> norm_num,gridPoint_lineMap G _ _⟩
  have rowEnd : p .row 1 = p .down 0 := by
    simp [p,gridPoint,Submission.Obl.Piccirillo__openBackwardGridRows.mix]
  have columnEnd : p .column 1 = p .up 0 := by
    simp [p,gridPoint,Submission.Obl.Piccirillo__openBackwardGridRows.mix]
  have before : G.corners c = [p .row 0,p .down 0,p .column 0,p .up 0] := by
    simp [Grid.corners,p,gridPoint,Submission.Obl.Piccirillo__openBackwardGridRows.rowX,
      Submission.Obl.Piccirillo__openBackwardGridRows.colZ,Submission.Obl.Piccirillo__openBackwardGridRows.mix]
  have after : (block G c).map (fun k => point G 0 k 0) =
      [p .row 0,p .row (1/2),p .down 0,p .column 0,p .column (1/2),p .up 0] := by
    simp [block,p,point,sourcePoint,basePart,baseTime]
  rw [before,after,← rowEnd,← columnEnd]
  exact split_two_edges _ _ _ _ _ (middle .row) (middle .column)

private theorem initial_walk (xs : List G.Slot) (b : R3) :
    WalkMap id (xs.flatMap G.corners) b ((xs.flatMap (block G)).map (fun k => point G 0 k 0)) := by
  induction xs generalizing b with
  | nil => exact WalkMap.ident [] b
  | cons c cs ih => exact List.map_append .. ▸ WalkMap.append (block_walk G c _) (ih b)

theorem oriented_subdivision (c : G.Slot) :
    Carries id (loop (spatialPolygon G c)) (loop (poly G 0 c)) := by
  apply WalkMap.closed
  exact initial_walk G _ _

theorem initial_reparam : Step G.link (stage G 0) := by
  apply Step.reparam (spatialGrid_isLink G) (stage_link G (by simp))
  constructor
  · rintro P ⟨c,hc,vertices⟩
    have eq : P = spatialPolygon G c := knot_ext vertices
    exact ⟨poly G 0 c,⟨⟨c,hc⟩,rfl⟩,eq ▸ oriented_subdivision G c⟩
  · rintro _ ⟨r,rfl⟩
    exact ⟨spatialPolygon G r.val,⟨r.val,r.property,rfl⟩,oriented_subdivision G _⟩

end

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes
