-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskHints/Right02.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLookupData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanCrossings

/- The lookup keys, arrows, and child indices are from this LOT tree, o134/x0351 at d08cc0d, DiskHints/Right02.lean. -/
/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def right02Layout : Layout := ⟨8,4,[(6,3)],[0,1,2,4,5,7]⟩

private def right02Parents : WordTape :=
(.block 5 0xc4100)

private def right02Offsets : WordTape :=
(.block 2 0xe4)

private def right02PortsKeys : WordTape :=
(.block 15 0x8c071809032a064)

private def right02PortsValues : WordTape :=
(.block 47 0x8a4602000000c9500400000228819000000315042000000)

private def right02PortsDisplacements : WordTape :=
(.block 0 0)

private def right02PortsSlots : WordTape :=
(.block 2 0x100380)

private def right02LiftsKeys : WordTape :=
(.block 90 0x2301000000000000230140040c80000000000008c07001032000000000000230100040c800000000000040c90010320000000000001032000)

private def right02LiftsValues : WordTape :=
(.block 11 0x40080100200400)

private def right02LiftsDisplacements : WordTape :=
(.block 0 0)

private def right02LiftsSlots : WordTape :=
(.block 3 0x4642)

def right02Chart : IndexChart := ⟨right02Parents, right02Offsets⟩

def right02Cache : Lookups := ⟨⟨4, right02PortsKeys, right02PortsValues, ⟨4,11,379620975769961571,2821899173117122157, right02PortsDisplacements, right02PortsSlots⟩⟩,
  ⟨5, right02LiftsKeys, right02LiftsValues, ⟨2,11,1466262592793933963,1941683587645145395, right02LiftsDisplacements, right02LiftsSlots⟩⟩⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
