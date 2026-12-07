-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness12 : Witness := [
    (⟨4605,5408,0⟩, 1), (⟨4644,1892,1⟩, -2), (⟨4644,1892,4⟩, 2), (⟨4660,1714,1⟩, 2),
    (⟨4660,1785,0⟩, 2), (⟨4660,3473,0⟩, -2), (⟨4807,5530,0⟩, 1), (⟨5248,1904,0⟩, -2)]

def image12 : Chain := [
    ((287495711622902, []), -2), ((292551793285170, []), 2), ((292609539729722, []), -2),
    ((448020912748520, []), 2), ((465396507875550, []), 2), ((758916463788282, []), 2),
    ((815382114125712, []), -2), ((848685921674010, []), -1), ((855625008391692, []), 1),
    ((930084788835972, []), 1), ((935485258589912, []), -1)]

theorem graded12 : witness12.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness12.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image12_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness12) k = sumAt image12 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
