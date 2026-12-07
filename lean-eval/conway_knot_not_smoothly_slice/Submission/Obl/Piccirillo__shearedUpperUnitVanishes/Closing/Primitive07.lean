-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive07.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness07 : Witness := [
    (⟨3983,5542,0⟩, 1), (⟨3984,1820,0⟩, 1), (⟨3984,1846,0⟩, -1), (⟨3984,4704,4⟩, -4),
    (⟨3984,4716,0⟩, -4), (⟨3984,5374,0⟩, -1), (⟨3984,5381,0⟩, 1), (⟨3984,5395,0⟩, -2)]

def image07 : Chain := [
    ((37941762417032, []), -1), ((251859835958556, []), 1), ((262328539637040, []), -1),
    ((489807696428400, []), -4), ((494757165843906, []), -4), ((834190574757806, []), -1),
    ((838545059157806, []), 1), ((847392594870072, []), -2), ((943668726413672, []), 1)]

theorem graded07 : witness07.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness07.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image07_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness07) k = sumAt image07 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
