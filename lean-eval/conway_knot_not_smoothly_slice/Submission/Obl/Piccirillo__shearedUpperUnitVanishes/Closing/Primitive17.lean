-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive17.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness17 : Witness := [
    (⟨5622,1688,2⟩, 1), (⟨5622,1688,32⟩, 1), (⟨5622,2936,0⟩, 1), (⟨5622,5194,0⟩, 2),
    (⟨5623,1932,0⟩, 2), (⟨5626,1802,0⟩, 2), (⟨5627,1890,0⟩, 2), (⟨5628,3829,0⟩, -2)]

def image17 : Chain := [
    ((287213502443250, []), 2), ((291986911053000, []), 2), ((970638667100550, []), -2),
    ((986855071648250, []), 2), ((992366206902180, []), 1), ((992444837063556, []), 1),
    ((995419316221022, []), -2), ((998036045948972, []), -1), ((999455333804732, []), 2),
    ((1001604797107740, []), 2), ((1002310928237730, []), 2), ((1002537748254252, []), 2),
    ((1003029723045380, []), -2), ((1003951360391672, []), -2)]

theorem graded17 : witness17.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness17.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image17_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness17) k = sumAt image17 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
