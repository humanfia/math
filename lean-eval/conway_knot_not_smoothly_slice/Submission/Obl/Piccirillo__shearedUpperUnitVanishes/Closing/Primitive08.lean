-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness08 : Witness := [
    (⟨4113,1808,0⟩, -2), (⟨4113,1900,0⟩, -2), (⟨4116,1808,0⟩, -2), (⟨4117,1900,0⟩, 2),
    (⟨4135,1802,0⟩, -2), (⟨4151,1668,0⟩, 2), (⟨4151,4027,2⟩, 2), (⟨4269,1908,0⟩, -2)]

def image08 : Chain := [
    ((35552485470690, []), -2), ((52502204551440, []), -2), ((263061491708070, []), -2),
    ((287213502443250, []), -2), ((287216485188906, []), -2), ((287495711622902, []), 2),
    ((291986911053000, []), -2), ((292551793285170, []), -2), ((292609539729722, []), 2),
    ((297180448961006, []), 2), ((297180966128906, []), -2), ((297182310767552, []), -2),
    ((652791181399062, []), 2), ((955914654419030, []), 2)]

theorem graded08 : witness08.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness08.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image08_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness08) k = sumAt image08 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
