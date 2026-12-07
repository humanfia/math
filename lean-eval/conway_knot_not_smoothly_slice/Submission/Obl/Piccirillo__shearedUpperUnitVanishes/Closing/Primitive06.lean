-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive06.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness06 : Witness := [
    (⟨3442,5530,0⟩, -1), (⟨3501,5526,0⟩, -1), (⟨3976,5524,0⟩, 1), (⟨3979,5526,0⟩, 1),
    (⟨3983,1682,0⟩, -1), (⟨3983,1702,0⟩, 1), (⟨3983,4726,1⟩, -1), (⟨3983,4726,8⟩, -4)]

def image06 : Chain := [
    ((250090645390770, []), 2), ((250846282706256, []), -1), ((251859835958556, []), -1),
    ((262328539637040, []), 1), ((449963050090556, []), -1), ((489807696428400, []), 4),
    ((499033489988306, []), 3), ((847392594870072, []), 2), ((867858516735282, []), -1),
    ((867859695113222, []), 1), ((931297207051406, []), 1), ((931301113252302, []), -1),
    ((931353054296006, []), -1), ((932662434528006, []), 1), ((932698837994042, []), 1),
    ((932731271881850, []), 1), ((935485258589912, []), 1)]

theorem graded06 : witness06.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness06.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image06_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness06) k = sumAt image06 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
