-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive05.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness05 : Witness := [
    (⟨2587,5522,0⟩, 1), (⟨2649,5560,0⟩, 1), (⟨2667,1908,0⟩, -2), (⟨2687,1882,0⟩, -2),
    (⟨2689,1686,0⟩, 2), (⟨2701,1908,0⟩, -2), (⟨2705,5522,0⟩, 3), (⟨2713,5560,0⟩, 1)]

def image05 : Chain := [
    ((49305050301780, []), 1), ((52038802233056, []), -2), ((52346606894120, []), 2),
    ((54243040875156, []), 1), ((498132471411042, []), -3), ((758916463788282, []), -2),
    ((930084788835972, []), -1), ((933321838250172, []), -1), ((955813988486322, []), 1),
    ((955814606811252, []), -1), ((955815596131556, []), 2), ((955816214457006, []), -1),
    ((955817698438902, []), 1), ((1070991239630006, []), -2)]

theorem graded05 : witness05.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness05.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image05_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness05) k = sumAt image05 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
