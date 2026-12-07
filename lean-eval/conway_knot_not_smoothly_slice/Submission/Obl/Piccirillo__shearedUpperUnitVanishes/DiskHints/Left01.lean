-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskHints/Left01.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLookupData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanCrossings

/- The lookup keys, arrows, and child indices are from this LOT tree, o134/x0351 at d08cc0d, DiskHints/Left01.lean. -/
/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def left01Layout : Layout := ⟨4,0,[],[2,0,1,3]⟩

private def left01Parents : WordTape :=
(.block 4 0x80)

private def left01Offsets : WordTape :=
(.block 1 0x2)

private def left01PortsKeys : WordTape :=
(.block 1 0x2)

private def left01PortsValues : WordTape :=
(.block 38 0x40c8000002301000000)

private def left01PortsDisplacements : WordTape :=
(.block 0 0)

private def left01PortsSlots : WordTape :=
(.block 1 0x2)

private def left01LiftsKeys : WordTape :=
(.block 12 0xc00400)

private def left01LiftsValues : WordTape :=
(.block 11 0x200400)

private def left01LiftsDisplacements : WordTape :=
(.block 0 0)

private def left01LiftsSlots : WordTape :=
(.block 1 0x4)

def left01Chart : IndexChart := ⟨left01Parents, left01Offsets⟩

def left01Cache : Lookups := ⟨⟨2, left01PortsKeys, left01PortsValues, ⟨1,5,4268619595406725863,4203806734953325815, left01PortsDisplacements, left01PortsSlots⟩⟩,
  ⟨2, left01LiftsKeys, left01LiftsValues, ⟨1,5,4268619595406725863,4203806734953325815, left01LiftsDisplacements, left01LiftsSlots⟩⟩⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
