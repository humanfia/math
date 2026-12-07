-- Adapted from LOT o145, 59fe0038 at 59fe003816c6, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskHints/Left04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLookupData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanCrossings

/- The lookup keys, arrows, and child indices are from this LOT tree, o134/x0351 at d08cc0d, DiskHints/Left04.lean. -/
/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def left04Layout : Layout := ⟨10,6,[(6,2),(8,3)],[0,1,9,7,4,5]⟩

private def left04Parents : WordTape :=
(.block 7 0x2c509101cb860a10193040400)

private def left04Offsets : WordTape :=
(.block 4 0xdcba87653210)

private def left04PortsKeys : WordTape :=
(.block 24 0x8a46038a46028a20658a206464a80364a80204286b04286a)

private def left04PortsValues : WordTape :=
(.block 47 0x8a4602000009148c04000002291808000004510320000008a4602000000c95004000000091a2800000021435000000)

private def left04PortsDisplacements : WordTape :=
(.block 2 0x4f)

private def left04PortsSlots : WordTape :=
(.block 3 0x1400007180163)

private def left04LiftsKeys : WordTape :=
(.block 99 0x4523010000000000452301c218a460200000000008a4603841148c040000000001148c07046291808000000000229180e0845230100000000004523014018a460200000000008a4602801148c040000000001148c040822918080000000002291808084523010000000000325401c008a4602000000000064a8020011440c80000000001148c07006288190000000000229180e0045103200000000004523010008a206400000000008a20658411440c800000000011440cb02228819000000000022881920045103200000000004510320208a206400000000008a20640111440c800000000000850d7002288190000000000010a1a800325401000000000032540140064a802000000000064a8020000850d40000000000c9500700010a1a8000000000192a008000214350000000000021435400)

private def left04LiftsValues : WordTape :=
(.block 27 0x421000084000010000002008000400000082000010800002084210400000080000010000002040000400000084000010200002000000420000081000010000002000000400000080000010000002000000400)

private def left04LiftsDisplacements : WordTape :=
(.block 3 0x6400001c0)

private def left04LiftsSlots : WordTape :=
(.block 5 0x1c00a001300000b81c05b700208009000343216006a0000c0501e000220024a0)

def left04Chart : IndexChart := ⟨left04Parents, left04Offsets⟩

def left04Cache : Lookups := ⟨⟨8, left04PortsKeys, left04PortsValues, ⟨4,17,1996453598884711015,2019316446264422223, left04PortsDisplacements, left04PortsSlots⟩⟩,
  ⟨25, left04LiftsKeys, left04LiftsValues, ⟨12,51,3832249195172017133,4178359148033082843, left04LiftsDisplacements, left04LiftsSlots⟩⟩⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
