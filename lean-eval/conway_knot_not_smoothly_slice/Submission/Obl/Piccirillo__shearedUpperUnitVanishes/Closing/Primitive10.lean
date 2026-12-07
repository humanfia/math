-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive10.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness10 : Witness := [
    (⟨4301,5526,0⟩, -1), (⟨4302,5524,0⟩, 1), (⟨4304,1702,0⟩, 1), (⟨4462,5542,0⟩, 2),
    (⟨4468,3970,0⟩, -2), (⟨4468,3985,0⟩, 2), (⟨4468,4024,4⟩, 4), (⟨4468,4024,8⟩, 2)]

def image10 : Chain := [
    ((250090645390770, []), -2), ((262278624215342, []), -2), ((286731043995090, []), -2),
    ((297180448961006, []), -2), ((297180966128906, []), 2), ((297182310767552, []), 2),
    ((341466215749220, []), 1), ((396723955402830, []), 2), ((398146452264056, []), -2),
    ((398861111822556, []), 2), ((449963050090556, []), 1), ((870557800711872, []), 4),
    ((880857376015322, []), 2), ((931287197449002, []), -2), ((931353054296006, []), 1),
    ((931401578671256, []), 1), ((932661579421572, []), -1), ((932698837994042, []), -1),
    ((932769692414562, []), -1), ((943669832304890, []), 2)]

theorem graded10 : witness10.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness10.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image10_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness10) k = sumAt image10 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
