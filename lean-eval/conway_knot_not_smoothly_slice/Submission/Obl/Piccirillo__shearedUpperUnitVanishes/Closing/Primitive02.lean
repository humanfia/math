-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive02.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness02 : Witness := [
    (⟨2441,5408,0⟩, -1), (⟨2442,4027,0⟩, -1), (⟨2442,4707,0⟩, 1), (⟨2442,4726,0⟩, 1),
    (⟨2479,4728,0⟩, 4), (⟨2480,5390,0⟩, -4), (⟨2481,1675,0⟩, -4), (⟨2481,1801,0⟩, 1)]

def image02 : Chain := [
    ((35494373978940, []), 4), ((35495875339122, []), -1), ((35552485470690, []), 1),
    ((37941097173590, []), -1), ((38062082455256, []), 4), ((38063637171902, []), -1),
    ((129035548062542, []), -4), ((263061491708070, []), 1), ((490976542998090, []), 1),
    ((496858387992720, []), 4), ((496858432573362, []), 4), ((499033489988306, []), 1),
    ((499809269295810, []), 4), ((499878084708162, []), -4), ((834190574757806, []), -5),
    ((838545059157806, []), 4), ((844291785833300, []), -4), ((855625008391692, []), -1),
    ((928397042143272, []), 4)]

theorem graded02 : witness02.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness02.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image02_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness02) k = sumAt image02 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
