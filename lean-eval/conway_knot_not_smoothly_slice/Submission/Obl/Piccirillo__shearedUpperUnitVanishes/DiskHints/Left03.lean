-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskHints/Left03.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLookupData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanCrossings

/- The lookup keys, arrows, and child indices are from this LOT tree, o134/x0351 at d08cc0d, DiskHints/Left03.lean. -/
/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def left03Layout : Layout := ⟨8,4,[(6,0)],[4,7,1,5,2,3]⟩

private def left03Parents : WordTape :=
(.block 7 0x244070c0c10)

private def left03Offsets : WordTape :=
(.block 3 0x2c692200)

private def left03PortsKeys : WordTape :=
(.block 15 0x8c0718081238246)

private def left03PortsValues : WordTape :=
(.block 47 0x8a46020000011440c800000192a00800000021435000000)

private def left03PortsDisplacements : WordTape :=
(.block 0 0)

private def left03PortsSlots : WordTape :=
(.block 2 0x4380)

private def left03LiftsKeys : WordTape :=
(.block 90 0x23010000000000002301c108c040000000000008c0702230100000000000023014008c040000000000008c0404230100000000000023010088c04000000000000048f0023010000000000000123000048c000000000000048f0001230000000000000123400)

private def left03LiftsValues : WordTape :=
(.block 11 0x4208210021040880100200400)

private def left03LiftsDisplacements : WordTape :=
(.block 1 0x40)

private def left03LiftsSlots : WordTape :=
(.block 4 0x65000028140003070)

def left03Chart : IndexChart := ⟨left03Parents, left03Offsets⟩

def left03Cache : Lookups := ⟨⟨4, left03PortsKeys, left03PortsValues, ⟨2,9,1686948248341400495,3614256289465642383, left03PortsDisplacements, left03PortsSlots⟩⟩,
  ⟨9, left03LiftsKeys, left03LiftsValues, ⟨7,19,3076911494784202299,1828644208854993327, left03LiftsDisplacements, left03LiftsSlots⟩⟩⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
