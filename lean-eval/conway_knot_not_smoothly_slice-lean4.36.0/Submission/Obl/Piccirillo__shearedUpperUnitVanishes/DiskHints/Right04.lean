-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskHints/Right04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLookupData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanCrossings

/- The lookup keys, arrows, and child indices are from this LOT tree, o134/x0351 at d08cc0d, DiskHints/Right04.lean. -/
/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def right04Layout : Layout := ⟨10,6,[(8,4)],[0,1,2,3,6,9,5,7]⟩

private def right04Parents : WordTape :=
(.block 7 0x2c509101c303040400)

private def right04Offsets : WordTape :=
(.block 4 0xaaaaaa987654443210)

private def right04PortsKeys : WordTape :=
(.block 24 0x8a46038a46028a20658a2064468a03468a02402a69402a682680a52680a4)

private def right04PortsValues : WordTape :=
(.block 55 0x33a2918080000054762301000000ce8a206400000151d840c8000001922bb0080000052734601000000048a2c6e00000149c058d00000018a2b83100000051734062000000)

private def right04PortsDisplacements : WordTape :=
(.block 0 0)

private def right04PortsSlots : WordTape :=
(.block 4 0x3254107600009800)

private def right04LiftsKeys : WordTape :=
(.block 99 0x2291808000000000229180a004510320000000000452301c008a206400000000008a46020011440c800000000011440c900228819000000000009a0296004510320000000000134052000468a0200000000008a46038008d14040000000001148c040011a280800000000011a280a002345010000000000134052c00468a0200000000002680a40008054d000000000011440cb00100a9a00000000002288190002015340000000000234501c00402a680000000000468a020008054d000000000008054d300100a9a0000000000100a9a2001340520000000000134052400)

private def right04LiftsValues : WordTape :=
(.block 11 0x20040080100200400801002004008010020040080100200400)

private def right04LiftsDisplacements : WordTape :=
(.block 3 0x278140)

private def right04LiftsSlots : WordTape :=
(.block 5 0xe7ac0a4800000000334a06204720c11000000002000200)

def right04Chart : IndexChart := ⟨right04Parents, right04Offsets⟩

def right04Cache : Lookups := ⟨⟨10, right04PortsKeys, right04PortsValues, ⟨6,22,356632957986510193,2421506411545867521, right04PortsDisplacements, right04PortsSlots⟩⟩,
  ⟨18, right04LiftsKeys, right04LiftsValues, ⟨9,37,854616811773017999,2358072772152198725, right04LiftsDisplacements, right04LiftsSlots⟩⟩⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
