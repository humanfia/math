-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive03.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness03 : Witness := [
    (⟨2481,1921,0⟩, 1), (⟨2481,3964,0⟩, 1), (⟨2481,4660,0⟩, 1), (⟨2481,4721,2⟩, 4),
    (⟨2481,5321,0⟩, 1), (⟨2482,1935,16⟩, -1), (⟨2482,5522,0⟩, -1), (⟨2483,1900,0⟩, -1)]

def image03 : Chain := [
    ((35264980557056, []), -1), ((35497305235482, []), -1), ((37941097173590, []), 1),
    ((37941762417032, []), 1), ((38062082455256, []), 1), ((38062637707556, []), 1),
    ((38063637171902, []), 1), ((38065117883942, []), -1), ((129035548062542, []), 4),
    ((471675020604480, []), -1), ((473296493678262, []), 1), ((494757165843906, []), 4),
    ((496858387992720, []), -4), ((496858432573362, []), -4), ((496858566315300, []), -4),
    ((496939305150360, []), -4), ((498122517239622, []), 1), ((834190574757806, []), 6),
    ((838545059157806, []), -5), ((929939749372482, []), 1), ((957699942959256, []), 1),
    ((1071229498177806, []), -1)]

theorem graded03 : witness03.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness03.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image03_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness03) k = sumAt image03 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
