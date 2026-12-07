-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness04 : Witness := [
    (⟨2483,1926,0⟩, 1), (⟨2483,4724,0⟩, -1), (⟨2483,5390,0⟩, -5), (⟨2484,4664,0⟩, 1),
    (⟨2486,4660,0⟩, -1), (⟨2486,4662,0⟩, -1), (⟨2586,5526,0⟩, 1), (⟨2587,1905,0⟩, 1)]

def image04 : Chain := [
    ((35265289356222, []), 1), ((38062082455256, []), -5), ((38062637707556, []), -1),
    ((38065117883942, []), 1), ((44778708364410, []), -1), ((44989422689640, []), 1),
    ((49305050301780, []), -1), ((471675020604480, []), 1), ((473296493678262, []), -1),
    ((496858566315300, []), 4), ((498120196101842, []), 1), ((498122517239622, []), -1),
    ((498195680488506, []), -1), ((844165742575430, []), 5), ((844166091229832, []), -5),
    ((866594460414552, []), -1), ((931297207051406, []), 1), ((932731271881850, []), -1),
    ((932769692414562, []), 1), ((933321838250172, []), 1)]

theorem graded04 : witness04.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness04.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image04_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness04) k = sumAt image04 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
