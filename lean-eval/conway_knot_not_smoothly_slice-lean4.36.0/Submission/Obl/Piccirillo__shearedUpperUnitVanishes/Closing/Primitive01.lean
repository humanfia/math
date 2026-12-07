-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Primitive01.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.LeftDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.RightDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def witness01 : Witness := [
    (⟨2440,1808,0⟩, -1), (⟨2440,1900,0⟩, -1), (⟨2440,1926,0⟩, 1), (⟨2440,4724,0⟩, -1),
    (⟨2440,4728,0⟩, -4), (⟨2440,5390,0⟩, -5), (⟨2441,1808,0⟩, -1), (⟨2441,1900,0⟩, -1)]

def image01 : Chain := [
    ((35264980557056, []), 1), ((35265289356222, []), -1), ((35494373978940, []), -4),
    ((35495875339122, []), 1), ((35497305235482, []), 1), ((35552485470690, []), 1),
    ((263061491708070, []), 1), ((498120196101842, []), -1), ((498120597836840, []), -1),
    ((498195680488506, []), 1), ((499809269295810, []), -4), ((499878084708162, []), 4),
    ((844165742575430, []), -5), ((844166091229832, []), 5)]

theorem graded01 : witness01.all (fun z => grade 12 leftTable.disk rightTable.disk z.1 1 1) = true := by
  change witness01.all (fun z => (reader 12).grade leftTable.disk rightTable.disk z.1 1 1) = true
  decide +kernel

theorem image01_eq (k : Key) :
    sumAt (applyWitness 12 leftTable.disk rightTable.disk 1 witness01) k = sumAt image01 k := by
  exact equalRows_sound (by decide +kernel) k

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
