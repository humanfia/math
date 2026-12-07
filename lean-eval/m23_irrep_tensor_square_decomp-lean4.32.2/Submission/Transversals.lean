import Submission.Rigidity
import Submission.WordData

namespace Submission.M23.Design

def expectedOrbitSize : Nat → Nat
  | 0 => 23
  | 1 => 22
  | 2 => 21
  | 3 => 20
  | 4 => 16
  | 5 => 3
  | _ => 0

theorem levelWords_length (level : Fin 6) :
    (WordData.levelWords level.val).length = expectedOrbitSize level.val := by
  revert level
  decide

theorem levelWords_fix_earlier (level : Fin 6) (w : List Int)
    (hw : w ∈ WordData.levelWords level.val) (j : Fin level.val) :
    evaluateWord w (pointOfNat j.val) = pointOfNat j.val := by
  revert level w
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 100000 in
      decide

theorem levelWords_images_nodup (level : Fin 6) :
    ((WordData.levelWords level.val).map fun w =>
      evaluateWord w (pointOfNat level.val)).Nodup := by
  revert level
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 100000 in
      decide

theorem blockWord_sends_seed (i : Block) :
    (evaluatePairedWord (WordData.blockWord i.val)).2 0 = i := by
  revert i
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 100000 in
      decide

end Submission.M23.Design
