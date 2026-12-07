-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive14.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness14 : Witness := [
    (⟨5415,4728,0⟩, 4), (⟨5427,1707,4⟩, -1), (⟨5427,1926,0⟩, 1), (⟨5429,4728,16⟩, 4),
    (⟨5431,4039,0⟩, 4), (⟨5431,4726,16⟩, -4), (⟨5445,1926,0⟩, 2), (⟨5447,1673,0⟩, 2)]

def image14 : Chain := [
    ((44778708364410, []), 1), ((250846282706256, []), 1), ((499033489988306, []), -4),
    ((857849064972660, []), -4), ((866594460414552, []), -1), ((867858516735282, []), 1),
    ((867859695113222, []), -1), ((870557800711872, []), -4), ((878151345403542, []), -2),
    ((880857376015322, []), -2), ((943668726413672, []), -1), ((943669832304890, []), -2)]

theorem graded14 : witness14.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness14.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image14_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness14) k = sumAt image14 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
