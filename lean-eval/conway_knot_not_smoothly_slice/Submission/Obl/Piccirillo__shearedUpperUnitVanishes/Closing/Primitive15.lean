-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive15.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness15 : Witness := [
    (⟨5453,1926,0⟩, 2), (⟨5455,1890,0⟩, -2), (⟨5459,1890,0⟩, 2), (⟨5460,1792,0⟩, 2),
    (⟨5521,4728,0⟩, 4), (⟨5562,5324,0⟩, -1), (⟨5566,5512,0⟩, -1), (⟨5576,4608,16⟩, 1)]

def image15 : Chain := [
    ((857849064972660, []), 4), ((866594460414552, []), 2), ((871714553160156, []), 2),
    ((878151345403542, []), 2), ((885917632203792, []), 2), ((923354362855262, []), 1),
    ((928397042143272, []), -4), ((957011749522842, []), -1), ((957699942959256, []), -1),
    ((960374552798010, []), 1), ((967331698127892, []), -1), ((993086343659256, []), -2),
    ((993787952982006, []), -2), ((1001604797107740, []), -2), ((1002310928237730, []), -2)]

theorem graded15 : witness15.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness15.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image15_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness15) k = sumAt image15 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
