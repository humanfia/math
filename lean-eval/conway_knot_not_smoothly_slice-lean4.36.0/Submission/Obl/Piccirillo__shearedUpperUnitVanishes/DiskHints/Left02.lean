-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskHints/Left02.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLookupData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanCrossings

/- The lookup keys, arrows, and child indices are from this LOT tree, o134/x0351 at d08cc0d, DiskHints/Left02.lean. -/
/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def left02Layout : Layout := ⟨8,4,[(4,3),(6,2)],[7,5,0,1]⟩

private def left02Parents : WordTape :=
(.block 5 0x1882020)

private def left02Offsets : WordTape :=
(.block 3 0x8d0)

private def left02PortsKeys : WordTape :=
(.block 15 0x8c071809032a064)

private def left02PortsValues : WordTape :=
(.block 38 0x8c04000002301000004048c000002301000000)

private def left02PortsDisplacements : WordTape :=
(.block 0 0)

private def left02PortsSlots : WordTape :=
(.block 2 0x100380)

private def left02LiftsKeys : WordTape :=
(.block 90 0x230100000000000023014008c0400000000000040cb002301000000000000103200040c800000000000040cb0010320000000000001032400)

private def left02LiftsValues : WordTape :=
(.block 27 0x4090400000080104410000002000000400)

private def left02LiftsDisplacements : WordTape :=
(.block 1 0x8)

private def left02LiftsSlots : WordTape :=
(.block 3 0xc4088)

def left02Chart : IndexChart := ⟨left02Parents, left02Offsets⟩

def left02Cache : Lookups := ⟨⟨4, left02PortsKeys, left02PortsValues, ⟨4,11,379620975769961571,2821899173117122157, left02PortsDisplacements, left02PortsSlots⟩⟩,
  ⟨5, left02LiftsKeys, left02LiftsValues, ⟨4,13,3295195836078881875,2732607769579027265, left02LiftsDisplacements, left02LiftsSlots⟩⟩⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
