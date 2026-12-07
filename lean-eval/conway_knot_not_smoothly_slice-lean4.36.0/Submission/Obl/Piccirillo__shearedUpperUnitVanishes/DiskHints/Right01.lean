-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskHints/Right01.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLookupData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanCrossings

/- The lookup keys, arrows, and child indices are from this LOT tree, o134/x0351 at d08cc0d, DiskHints/Right01.lean. -/
/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def right01Layout : Layout := ⟨4,0,[],[0,2,3,1]⟩

private def right01Parents : WordTape :=
(.block 4 0x80)

private def right01Offsets : WordTape :=
(.block 1 0x2)

private def right01PortsKeys : WordTape :=
(.block 1 0x2)

private def right01PortsValues : WordTape :=
(.block 38 0x8c04000001032000000)

private def right01PortsDisplacements : WordTape :=
(.block 0 0)

private def right01PortsSlots : WordTape :=
(.block 1 0x2)

private def right01LiftsKeys : WordTape :=
(.block 11 0x200000)

private def right01LiftsValues : WordTape :=
(.block 11 0x200400)

private def right01LiftsDisplacements : WordTape :=
(.block 0 0)

private def right01LiftsSlots : WordTape :=
(.block 1 0x10)

def right01Chart : IndexChart := ⟨right01Parents, right01Offsets⟩

def right01Cache : Lookups := ⟨⟨2, right01PortsKeys, right01PortsValues, ⟨1,5,4268619595406725863,4203806734953325815, right01PortsDisplacements, right01PortsSlots⟩⟩,
  ⟨2, right01LiftsKeys, right01LiftsValues, ⟨1,5,4268619595406725863,4203806734953325815, right01LiftsDisplacements, right01LiftsSlots⟩⟩⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
