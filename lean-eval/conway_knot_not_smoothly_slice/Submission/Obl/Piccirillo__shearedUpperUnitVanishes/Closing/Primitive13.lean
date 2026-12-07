-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive13.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness13 : Witness := [
    (⟨5347,1904,0⟩, 2), (⟨5347,5560,1⟩, -2), (⟨5371,1882,0⟩, -2), (⟨5371,1886,0⟩, 2),
    (⟨5393,1685,0⟩, -2), (⟨5393,4724,0⟩, -2), (⟨5395,1668,0⟩, 2), (⟨5395,1720,0⟩, 2)]

def image13 : Chain := [
    ((52038802233056, []), 2), ((52346606894120, []), -2), ((52502204551440, []), 2),
    ((448020912748520, []), -2), ((498132471411042, []), 2), ((815382114125712, []), 2),
    ((955753764596556, []), 2), ((955755372191142, []), 2), ((955914654419030, []), -2),
    ((1070991239630006, []), 2)]

theorem graded13 : witness13.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness13.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image13_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness13) k = sumAt image13 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
