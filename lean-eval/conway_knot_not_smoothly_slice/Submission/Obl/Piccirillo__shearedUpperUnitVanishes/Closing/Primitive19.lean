-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive19.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness19 : Witness := [
    (⟨5769,5408,0⟩, 1), (⟨5770,1827,0⟩, -1), (⟨5770,5225,0⟩, -1), (⟨5770,5397,0⟩, -1),
    (⟨5802,1764,0⟩, -2)]

def image19 : Chain := [
    ((848685921674010, []), 1), ((855625008391692, []), -1), ((970628199023742, []), 2),
    ((1107612813468306, []), 1), ((1108154691436806, []), 1), ((1108392920018760, []), -1)]

theorem graded19 : witness19.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness19.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image19_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness19) k = sumAt image19 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
