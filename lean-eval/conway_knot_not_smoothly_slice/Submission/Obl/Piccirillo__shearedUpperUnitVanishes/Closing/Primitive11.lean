-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive11.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness11 : Witness := [
    (⟨4468,4024,16⟩, -2), (⟨4468,4024,32⟩, -2), (⟨4470,1890,4⟩, -2), (⟨4470,1890,32⟩, 2),
    (⟨4472,1888,32⟩, -2), (⟨4472,3985,0⟩, -2), (⟨4602,1904,0⟩, 1), (⟨4604,5487,0⟩, -1)]

def image11 : Chain := [
    ((262278624215342, []), 2), ((286731043995090, []), 2), ((396723955402830, []), -2),
    ((398146452264056, []), 2), ((398861111822556, []), -2), ((448020912748520, []), -1),
    ((855625008391692, []), 1), ((871714553160156, []), -2), ((923354362855262, []), -1)]

theorem graded11 : witness11.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness11.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image11_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness11) k = sumAt image11 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
