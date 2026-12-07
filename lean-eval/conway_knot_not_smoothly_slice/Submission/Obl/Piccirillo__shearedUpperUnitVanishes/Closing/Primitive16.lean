-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness16 : Witness := [
    (⟨5578,4604,16⟩, -1), (⟨5581,1808,0⟩, -2), (⟨5612,5301,32⟩, 1), (⟨5614,1890,0⟩, -2),
    (⟨5616,3829,0⟩, -2), (⟨5620,1569,32⟩, 1), (⟨5621,1670,8⟩, -2), (⟨5622,1659,0⟩, -2)]

def image16 : Chain := [
    ((287216485188906, []), 2), ((465396507875550, []), -2), ((652791181399062, []), -2),
    ((967331698127892, []), 1), ((970628199023742, []), -2), ((970638667100550, []), 2),
    ((986855071648250, []), -2), ((992366206902180, []), -1), ((992444837063556, []), -1),
    ((993086343659256, []), 2), ((993787952982006, []), 2), ((995419316221022, []), 2),
    ((998036045948972, []), 1), ((998260106919770, []), -1), ((999455333804732, []), -2),
    ((1107571479078612, []), 1)]

theorem graded16 : witness16.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness16.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image16_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness16) k = sumAt image16 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
