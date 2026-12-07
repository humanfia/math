-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive09.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness09 : Witness := [
    (⟨4273,1908,0⟩, -1), (⟨4275,5530,0⟩, -1), (⟨4275,5560,0⟩, 1), (⟨4289,5560,0⟩, -1),
    (⟨4294,5390,0⟩, -4), (⟨4298,5524,0⟩, -1), (⟨4299,1904,0⟩, 1), (⟨4299,5560,0⟩, 1)]

def image09 : Chain := [
    ((341466215749220, []), -1), ((448020912748520, []), 1), ((496939305150360, []), 4),
    ((844291785833300, []), 4), ((931287197449002, []), 2), ((931297207051406, []), -2),
    ((931301113252302, []), 1), ((931401578671256, []), -1), ((955813988486322, []), -1),
    ((955815596131556, []), 1), ((955817698438902, []), 1), ((955935122158200, []), 1)]

theorem graded09 : witness09.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness09.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image09_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness09) k = sumAt image09 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
