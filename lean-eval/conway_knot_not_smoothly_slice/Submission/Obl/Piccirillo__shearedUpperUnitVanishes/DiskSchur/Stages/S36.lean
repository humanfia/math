-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Stages/S36.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.PackedData

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Stages/S36.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S36

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- Original pre-cancellation generator IDs. The last destination is the marked row.

private def vertices : Bank :=
  (.block 547 0x500000442430441410441430941420440410641420440410b4041023f400742430341420c4142004041034142034040034042084041033f40054041033f400a3f40013e3f)

private def roles : Bank :=
  (.block 337 0x1000500020000000600000000000000000000000000000000000700030008000000000000000400000000)

private def heads : Bank :=
  (.block 116 0x80100030014004400380040054013)

private def tails : Bank :=
  (.block 51 0x800016000000080004a0000782000018000000000000)

private def input : Bank :=
  (.fields 10 0x3ebf53bde2b58c2abc9ba6e95e408360d835da62d3c3b49e13c00 0x40001580002b000050080004a00015020000c8000500800040080002e000120200010020000a80003c100003808000260000640000c800016040001500002c080002200009020000501000044000090200007040000580002c0800020080001100003c100001c100000e0000702000028200001c0000d04000040200001)

private def output : Bank :=
  (.fields 10 0xc22f2a9256822087c5da69da769da7560ed2789e13c00 0x800032000120200010020000b8000480800040080002a0000f040000e0200009800019000032000058100005400012020000b040000a80001e0800012080000a08000070000581000040100002e0000702000028200001c0000d04000040200001)

def stage : Stage := ⟨22, 4, DiskReplay.right05Products.width, DiskReplay.right05Products.patterns,
  vertices, roles, heads, tails, input, output,
  ⟨DiskReplay.right05Products.bits, 2, DiskReplay.right05Products.slots⟩⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S36
