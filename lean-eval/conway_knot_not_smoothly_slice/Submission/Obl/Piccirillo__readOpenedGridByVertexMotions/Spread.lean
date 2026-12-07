import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Strips
import Submission.Lib.GridPageTransport

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions

open LeanEval.KnotTheory Set Submission.Lib.RectangularDiagrams Submission.Lib.GridReturnMarks
open scoped unitInterval

noncomputable section

def spreadCorner (G : Grid) (c : G.Slot) (j : ℕ) : R3 :=
  xyz (if j ≤ 2 then (G.oRow c).val else (G.xRow c).val)
    (if j = 2 ∨ j = 3 then -1 else 0) (5*(c.val:ℝ) + j)

def spreadColumn (G : Grid) (c : G.Slot) : Set R3 :=
  (⋃ r ∈ (G.active c.val).erase (G.oRow c),
    segment ℝ (xyz r.val 0 (5*c.val)) (xyz r.val 0 (5*c.val+5))) ∪
  ⋃ j : Fin 5, segment ℝ (spreadCorner G c j.val) (spreadCorner G c (j.val+1))

def spread (G : Grid) : MarkedCarrier (Fin G.index × Fin 3) where
  carrier := (⋃ c, spreadColumn G c) ∪
    edgeUnion (returns (fun i _ => (cutRow G i).val) 0 (fun _ => 5*(G.size.val:ℝ))) 0
  mark k := xyz (cutRow G k.1).val (100 * quarter k.2) (5*(G.size.val:ℝ))

end
end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions
