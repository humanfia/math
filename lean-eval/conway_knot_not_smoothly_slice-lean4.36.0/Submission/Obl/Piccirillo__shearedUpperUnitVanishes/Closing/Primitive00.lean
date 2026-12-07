-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive00.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness00 : Witness := [
    (⟨1695,5560,0⟩, 2), (⟨1976,5560,0⟩, 2), (⟨2139,5526,0⟩, 1), (⟨2141,4724,0⟩, 1),
    (⟨2331,5574,0⟩, -2), (⟨2413,5560,0⟩, 1), (⟨2429,5560,16⟩, -1), (⟨2439,1905,2⟩, 1)]

def image00 : Chain := [
    ((44989422689640, []), -1), ((54243040875156, []), -1), ((490976542998090, []), -1),
    ((498120597836840, []), 1), ((498132471411042, []), 1), ((929939749372482, []), -1),
    ((932661579421572, []), 1), ((932662434528006, []), -1), ((955753764596556, []), -2),
    ((955755372191142, []), -2), ((955814606811252, []), 1), ((955815596131556, []), -3),
    ((955816214457006, []), 1), ((955816461787242, []), 1), ((955817698438902, []), -2),
    ((955935122158200, []), -1), ((1070992745026650, []), -1)]

theorem graded00 : witness00.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness00.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image00_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness00) k = sumAt image00 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
