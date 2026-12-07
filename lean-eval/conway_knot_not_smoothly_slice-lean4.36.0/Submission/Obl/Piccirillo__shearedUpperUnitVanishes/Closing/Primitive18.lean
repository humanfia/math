-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive18.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness18 : Witness := [
    (⟨5628,5374,0⟩, -2), (⟨5629,1888,0⟩, -2), (⟨5630,1887,0⟩, -2), (⟨5634,3362,32⟩, -1),
    (⟨5634,5234,0⟩, -1), (⟨5720,5560,32⟩, 1), (⟨5768,3988,0⟩, 1), (⟨5769,5324,0⟩, 1)]

def image18 : Chain := [
    ((885917632203792, []), -2), ((955816461787242, []), -1), ((957011749522842, []), 1),
    ((960374552798010, []), -1), ((998260106919770, []), 1), ((1002537748254252, []), -2),
    ((1003029723045380, []), 2), ((1003951360391672, []), 2), ((1070992745026650, []), 1),
    ((1071229498177806, []), 1), ((1107571479078612, []), -1), ((1107612813468306, []), -1),
    ((1108154691436806, []), -1), ((1108392920018760, []), 1), ((1143136217038506, []), 2)]

theorem graded18 : witness18.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness18.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image18_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness18) k = sumAt image18 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
