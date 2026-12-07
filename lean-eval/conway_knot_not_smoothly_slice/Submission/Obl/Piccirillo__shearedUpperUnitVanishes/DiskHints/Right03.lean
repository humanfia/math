-- Adapted from LOT o145, 59fe0038 at 59fe003816c6, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskHints/Right03.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLookupData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanCrossings

/- The lookup keys, arrows, and child indices are from this LOT tree, o134/x0351 at d08cc0d, DiskHints/Right03.lean. -/
/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def right03Layout : Layout := ⟨10,6,[(7,3),(8,2)],[0,1,6,4,5,9]⟩

private def right03Parents : WordTape :=
(.block 6 0x38c70a20610200)

private def right03Offsets : WordTape :=
(.block 4 0x86543210)

private def right03PortsKeys : WordTape :=
(.block 24 0x8a46038a46028a20658a206464a80364a80262a08562a084)

private def right03PortsValues : WordTape :=
(.block 47 0x468a020000008d14040000109a0290000002345010000008a46020000008d140400000228819000000201534000000)

private def right03PortsDisplacements : WordTape :=
(.block 3 0x908)

private def right03PortsSlots : WordTape :=
(.block 3 0x800f8000068d)

private def right03LiftsKeys : WordTape :=
(.block 99 0x1148c040000000001148c05002288190000000000229180e0045103200000000004523010018a206400000000008a46020011440c800000000011440c900192a008000000000229180e00325401000000000045230100164a80200000000008a4602000c950040000000000c950050018a8210000000000228819600315042000000000045103200062a084000000000064a803800c541080000000000c950040018a821000000000018a8212003150420000000000315042000)

private def right03LiftsValues : WordTape :=
(.block 27 0x104410000002000000400000081000010000002000000400000084000010000002000000400000080000010000002000000400)

private def right03LiftsDisplacements : WordTape :=
(.block 3 0x29000)

private def right03LiftsSlots : WordTape :=
(.block 4 0xe090870053412060dc0b0000000a000)

def right03Chart : IndexChart := ⟨right03Parents, right03Offsets⟩

def right03Cache : Lookups := ⟨⟨8, right03PortsKeys, right03PortsValues, ⟨4,17,1996453598884711015,2019316446264422223, right03PortsDisplacements, right03PortsSlots⟩⟩,
  ⟨15, right03LiftsKeys, right03LiftsValues, ⟨7,31,1251982107491973113,2692380204708895391, right03LiftsDisplacements, right03LiftsSlots⟩⟩⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
