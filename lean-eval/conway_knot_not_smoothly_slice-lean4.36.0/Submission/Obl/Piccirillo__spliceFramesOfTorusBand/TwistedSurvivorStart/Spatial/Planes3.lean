-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedSurvivorStart/Spatial/Planes3.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial.Edges

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def half11x0 : Region geometry :=
  let maskBits : ℕ := 0x40000000000000000000000000000000000000000000000000000000000000000000000
  ⟨⟨-1,-1,1⟩,v183,maskBits,(region geometry ⟨-1,-1,1⟩ v183 maskBits [282] (by decide +kernel)).lower⟩

def half11x1 : Region geometry :=
  let maskBits : ℕ := 0x40000010000000000000000000000000000000000000000000000000000000000000000
  ⟨⟨-1,-1,1⟩,v165,maskBits,(half11x0.extend v165 maskBits [256] (by decide +kernel)).lower⟩

def half11x2 : Region geometry :=
  let maskBits : ℕ := 0x40000010000004000000040000000000000000000000000000000000000000000000000
  ⟨⟨-1,-1,1⟩,v125,maskBits,(half11x1.extend v125 maskBits [198,230] (by decide +kernel)).lower⟩

def half11x3 : Region geometry :=
  let maskBits : ℕ := 0x40000010000004000000040000000000000002000000000000000000000000000000000
  ⟨⟨-1,-1,1⟩,v88,maskBits,(half11x2.extend v88 maskBits [133] (by decide +kernel)).lower⟩

def half11x4 : Region geometry :=
  let maskBits : ℕ := 0x40000010000004000000040000000000000002000000008000000000000000000000000
  ⟨⟨-1,-1,1⟩,v65,maskBits,(half11x3.extend v65 maskBits [99] (by decide +kernel)).lower⟩

def half11x5 : Region geometry :=
  let maskBits : ℕ := 0x40000010000004000000040000000000000002000000008000004000000000000000000
  ⟨⟨-1,-1,1⟩,v48,maskBits,(half11x4.extend v48 maskBits [74] (by decide +kernel)).lower⟩

def half11x6 : Region geometry :=
  let maskBits : ℕ := 0x40000010010004000000040000000000000002000000008001004000000000000000000
  ⟨⟨-1,-1,1⟩,v158,maskBits,(half11x5.extend v158 maskBits [84,244] (by decide +kernel)).lower⟩

def half11x7 : Region geometry :=
  let maskBits : ℕ := 0x50000010010004000000040000000000000002000000008001004000000000000000000
  ⟨⟨-1,-1,1⟩,v181,maskBits,(half11x6.extend v181 maskBits [280] (by decide +kernel)).lower⟩

def half11x8 : Region geometry :=
  let maskBits : ℕ := 0x50000010030004000000040000000000000002000000008001804000000000000000000
  ⟨⟨-1,-1,1⟩,v53,maskBits,(half11x7.extend v53 maskBits [83,245] (by decide +kernel)).lower⟩

def half11x9 : Region geometry :=
  let maskBits : ℕ := 0x50000010030004010000040800000000008002000004008001804000000000000000000
  ⟨⟨-1,-1,1⟩,v71,maskBits,(half11x8.extend v71 maskBits [110,147,191,220] (by decide +kernel)).lower⟩

def half11x10 : Region geometry :=
  let maskBits : ℕ := 0x50014010030004010000040800000000008002000004008001804000000000000000000
  ⟨⟨-1,-1,1⟩,v172,maskBits,(half11x9.extend v172 maskBits [266,268] (by decide +kernel)).lower⟩

def half11x11 : Region geometry :=
  let maskBits : ℕ := 0x50014010030004010000040800000000008002000004008001804000000000020000000
  ⟨⟨-1,-1,1⟩,v21,maskBits,(half11x10.extend v21 maskBits [29] (by decide +kernel)).lower⟩

def half11x12 : Region geometry :=
  let maskBits : ℕ := 0x50014010030004010000040800000000008002000004008001804010000000020000000
  ⟨⟨-1,-1,1⟩,v42,maskBits,(half11x11.extend v42 maskBits [64] (by decide +kernel)).lower⟩

def half11x13 : Region geometry :=
  let maskBits : ℕ := 0x50014010030004010100040800000000008002000804008001804010000000020000000
  ⟨⟨-1,-1,1⟩,v135,maskBits,(half11x12.extend v135 maskBits [119,212] (by decide +kernel)).lower⟩

def half12x0 : Region geometry :=
  let maskBits : ℕ := 0x10000004000001000000010000000000000000000000000000000000000000000000000
  ⟨⟨1,0,1⟩,v123,maskBits,(region geometry ⟨1,0,1⟩ v123 maskBits [196,228,254,280] (by decide +kernel)).lower⟩

def half12x1 : Region geometry :=
  let maskBits : ℕ := 0x10000004000001000000010000000000000080000000000000000000000000000000000
  ⟨⟨1,0,1⟩,v90,maskBits,(half12x0.extend v90 maskBits [139] (by decide +kernel)).lower⟩

def half12x2 : Region geometry :=
  let maskBits : ℕ := 0x10000004000001000000010000000000000080000000080000000000000000000000000
  ⟨⟨1,0,1⟩,v67,maskBits,(half12x1.extend v67 maskBits [103] (by decide +kernel)).lower⟩

def half12x3 : Region geometry :=
  let maskBits : ℕ := 0x10000004000001000000010000000000000080000000080000080000000000000000000
  ⟨⟨1,0,1⟩,v50,maskBits,(half12x2.extend v50 maskBits [79] (by decide +kernel)).lower⟩

def half12x4 : Region geometry :=
  let maskBits : ℕ := 0x10000004000001040000010000000000000080000000080000080000000000000000000
  ⟨⟨1,0,1⟩,v142,maskBits,(half12x3.extend v142 maskBits [222] (by decide +kernel)).lower⟩

def half12x5 : Region geometry :=
  let maskBits : ℕ := 0x3000000c000003040000030000000000000080000000080000080000000000000000000
  ⟨⟨1,0,1⟩,v125,maskBits,(half12x4.extend v125 maskBits [197,229,255,281] (by decide +kernel)).lower⟩

def half12x6 : Region geometry :=
  let maskBits : ℕ := 0x3000000c000003040000030000000000000084000000080000080000000000000000000
  ⟨⟨1,0,1⟩,v88,maskBits,(half12x5.extend v88 maskBits [134] (by decide +kernel)).lower⟩

def half12x7 : Region geometry :=
  let maskBits : ℕ := 0x3000000c000003040000030000000000000084000000090000080000000000000000000
  ⟨⟨1,0,1⟩,v65,maskBits,(half12x6.extend v65 maskBits [100] (by decide +kernel)).lower⟩

def half12x8 : Region geometry :=
  let maskBits : ℕ := 0x3000000c000003040000030000000000000084000000090000088000000000000000000
  ⟨⟨1,0,1⟩,v48,maskBits,(half12x7.extend v48 maskBits [75] (by decide +kernel)).lower⟩

def half12x9 : Region geometry :=
  let maskBits : ℕ := 0x3000000c0000030400000310000000000040840000002d00002a8000009000000050000
  ⟨⟨1,0,1⟩,v68,maskBits,(half12x8.extend v68 maskBits [16,18,48,51,77,81,102,105,146,192] (by decide +kernel)).lower⟩

def half12x10 : Region geometry :=
  let maskBits : ℕ := 0x3000000c0000030400000310000000000040840000002d00002a80000090000200d0000
  ⟨⟨1,0,1⟩,v18,maskBits,(half12x9.extend v18 maskBits [19,29] (by decide +kernel)).lower⟩

def half12x11 : Region geometry :=
  let maskBits : ℕ := 0x3000000c0000030401000310000000000040840000002d00002a800000940002c8d4000
  ⟨⟨1,0,1⟩,v136,maskBits,(half12x10.extend v136 maskBits [14,23,26,27,46,212] (by decide +kernel)).lower⟩

def half13x0 : Region geometry :=
  let maskBits : ℕ := 0x800000000000000000000000080000000000000000000000000000
  ⟨⟨-1,0,-1⟩,v76,maskBits,(region geometry ⟨-1,0,-1⟩ v76 maskBits [115,215] (by decide +kernel)).lower⟩

def half13x1 : Region geometry :=
  let maskBits : ℕ := 0x800000000000000000000000180000000000000000000000000400
  ⟨⟨-1,0,-1⟩,v77,maskBits,(half13x0.extend v77 maskBits [10,116] (by decide +kernel)).lower⟩

def half13x2 : Region geometry :=
  let maskBits : ℕ := 0x40000010000000800000000000000000000000180000001000000000000000000400
  ⟨⟨-1,0,-1⟩,v158,maskBits,(half13x1.extend v158 maskBits [84,244,270] (by decide +kernel)).lower⟩

def half13x3 : Region geometry :=
  let maskBits : ℕ := 0x40000010000000c00000100000000010000000180000001000002600000000000400
  ⟨⟨-1,0,-1⟩,v36,maskBits,(half13x2.extend v36 maskBits [57,58,61,148,188,214] (by decide +kernel)).lower⟩

def half13x4 : Region geometry :=
  let maskBits : ℕ := 0x40000010000000c00000100000000010000000180000001000002601080000000400
  ⟨⟨-1,0,-1⟩,v30,maskBits,(half13x3.extend v30 maskBits [43,48] (by decide +kernel)).lower⟩

def half13x5 : Region geometry :=
  let maskBits : ℕ := 0x40000010000000c00000100000000010000000180000001021002601080000000400
  ⟨⟨-1,0,-1⟩,v48,maskBits,(half13x4.extend v48 maskBits [72,77] (by decide +kernel)).lower⟩

def half13x6 : Region geometry :=
  let maskBits : ℕ := 0x40000010000000c00000100000000010000000180042001021002601080000000400
  ⟨⟨-1,0,-1⟩,v65,maskBits,(half13x5.extend v65 maskBits [97,102] (by decide +kernel)).lower⟩

def half13x7 : Region geometry :=
  let maskBits : ℕ := 0x40000010000000c00000100000000010000800180042001021002601080000000400
  ⟨⟨-1,0,-1⟩,v88,maskBits,(half13x6.extend v88 maskBits [131] (by decide +kernel)).lower⟩

def half13x8 : Region geometry :=
  let maskBits : ℕ := 0x40000010000800c00000100000000010000800180042001021002601080000000400
  ⟨⟨-1,0,-1⟩,v148,maskBits,(half13x7.extend v148 maskBits [227] (by decide +kernel)).lower⟩

def half14x0 : Region geometry :=
  let maskBits : ℕ := 0x400000000000000000000000000000000000000000000000000000000000000000000
  ⟨⟨1,0,-1⟩,v177,maskBits,(region geometry ⟨1,0,-1⟩ v177 maskBits [274] (by decide +kernel)).lower⟩

def half14x1 : Region geometry :=
  let maskBits : ℕ := 0x400000000000000000000000000800000000000000000000000000000000000000000
  ⟨⟨1,0,-1⟩,v106,maskBits,(half14x0.extend v106 maskBits [167] (by decide +kernel)).lower⟩

def half14x2 : Region geometry :=
  let maskBits : ℕ := 0x400000000000040000000000000800000000000000000000000000000000000000000
  ⟨⟨1,0,-1⟩,v142,maskBits,(half14x1.extend v142 maskBits [222] (by decide +kernel)).lower⟩

def half14x3 : Region geometry :=
  let maskBits : ℕ := 0x400000000000040000000000000800000000000000000000000000000000000000100
  ⟨⟨1,0,-1⟩,v7,maskBits,(half14x2.extend v7 maskBits [8] (by decide +kernel)).lower⟩

def half14x4 : Region geometry :=
  let maskBits : ℕ := 0x400000000000040000000000000800000000000000000000000000000010000000100
  ⟨⟨1,0,-1⟩,v27,maskBits,(half14x3.extend v27 maskBits [40] (by decide +kernel)).lower⟩

def half14x5 : Region geometry :=
  let maskBits : ℕ := 0x400000000000040000000000000800000000000000000000000200000010000000100
  ⟨⟨1,0,-1⟩,v45,maskBits,(half14x4.extend v45 maskBits [69] (by decide +kernel)).lower⟩

def half14x6 : Region geometry :=
  let maskBits : ℕ := 0x400000000000040000000000000800000000000000000400000200000010000000100
  ⟨⟨1,0,-1⟩,v62,maskBits,(half14x5.extend v62 maskBits [94] (by decide +kernel)).lower⟩

def half14x7 : Region geometry :=
  let maskBits : ℕ := 0x400000000000040000000000000800000000000000000400000200000010400000100
  ⟨⟨1,0,-1⟩,v23,maskBits,(half14x6.extend v23 maskBits [34] (by decide +kernel)).lower⟩

def half14x8 : Region geometry :=
  let maskBits : ℕ := 0x400000000000040000000000000800000000000000000400000210000010400000100
  ⟨⟨1,0,-1⟩,v40,maskBits,(half14x7.extend v40 maskBits [64] (by decide +kernel)).lower⟩

def half14x9 : Region geometry :=
  let maskBits : ℕ := 0x1800346600280580034001800d00000080000430000c000300434300238c0c010c00040124
  ⟨⟨1,0,-1⟩,v175,maskBits,(half14x8.extend v175 maskBits [2,5,18,35,50,51,58,59,63,65,80,81,86,88,89,104,105,122,123,140,141,146,192,194,195,207,208,224,225,239,240,242,251,253,265,266,269,270,276,277,291,292] (by decide +kernel)).lower⟩

def half15x0 : Region geometry :=
  let maskBits : ℕ := 0x800000000000000000000000000000000000000000000
  ⟨⟨-1,0,1⟩,v114,maskBits,(region geometry ⟨-1,0,1⟩ v114 maskBits [179] (by decide +kernel)).lower⟩

def half15x1 : Region geometry :=
  let maskBits : ℕ := 0x1000000000800000000000000000000000000000000000000000000
  ⟨⟨-1,0,1⟩,v139,maskBits,(half15x0.extend v139 maskBits [216] (by decide +kernel)).lower⟩

def half15x2 : Region geometry :=
  let maskBits : ℕ := 0x1000000000800000000000000000000000000000000000020000000
  ⟨⟨-1,0,1⟩,v18,maskBits,(half15x1.extend v18 maskBits [29] (by decide +kernel)).lower⟩

def half15x3 : Region geometry :=
  let maskBits : ℕ := 0x40000000000001000000000800000000000000000000000000000400000020000000
  ⟨⟨-1,0,1⟩,v37,maskBits,(half15x2.extend v37 maskBits [58,270] (by decide +kernel)).lower⟩

def half15x4 : Region geometry :=
  let maskBits : ℕ := 0x60000000000001000000000800000000000000000000000000000400000020000000
  ⟨⟨-1,0,1⟩,v174,maskBits,(half15x3.extend v174 maskBits [269] (by decide +kernel)).lower⟩

def half15x5 : Region geometry :=
  let maskBits : ℕ := 0x60000000000001000000000800000000000000000000000200000400000220000000
  ⟨⟨-1,0,1⟩,v23,maskBits,(half15x4.extend v23 maskBits [33,81] (by decide +kernel)).lower⟩

def half15x6 : Region geometry :=
  let maskBits : ℕ := 0x200060000000000001000000000800000000000000000000000200000400000220000000
  ⟨⟨-1,0,1⟩,v186,maskBits,(half15x5.extend v186 maskBits [285] (by decide +kernel)).lower⟩

def half15x7 : Region geometry :=
  let maskBits : ℕ := 0x200060080000000001000000000800000000000000000000000200000400000220000000
  ⟨⟨-1,0,1⟩,v168,maskBits,(half15x6.extend v168 maskBits [259] (by decide +kernel)).lower⟩

def half15x8 : Region geometry :=
  let maskBits : ℕ := 0x200060080000020001000000000800000000000000000000000200000400000220000000
  ⟨⟨-1,0,1⟩,v151,maskBits,(half15x7.extend v151 maskBits [233] (by decide +kernel)).lower⟩

def half15x9 : Region geometry :=
  let maskBits : ℕ := 0x200060080000020041000001000800000004000000002000000200000400000220000000
  ⟨⟨-1,0,1⟩,v143,maskBits,(half15x8.extend v143 maskBits [109,146,192,222] (by decide +kernel)).lower⟩

def half16x0 : Region geometry :=
  let maskBits : ℕ := 0x20000008000002000000020040000000000044000000000000000000000000000000000
  ⟨⟨1,-1,1⟩,v89,maskBits,(region geometry ⟨1,-1,1⟩ v89 maskBits [134,138,186,197,229,255,281] (by decide +kernel)).lower⟩

def half16x1 : Region geometry :=
  let maskBits : ℕ := 0x20000008000002000000020840000000000044000001000000000000000000000000000
  ⟨⟨1,-1,1⟩,v119,maskBits,(half16x0.extend v119 maskBits [108,191] (by decide +kernel)).lower⟩

def half17x0 : Region geometry :=
  let maskBits : ℕ := 0x1000000000000000080000
  ⟨⟨-1,1,-1⟩,v54,maskBits,(region geometry ⟨-1,1,-1⟩ v54 maskBits [19,84] (by decide +kernel)).lower⟩

def half17x1 : Region geometry :=
  let maskBits : ℕ := 0x100000000010000000000000001000000000000000080000
  ⟨⟨-1,1,-1⟩,v119,maskBits,(half17x0.extend v119 maskBits [148,188] (by decide +kernel)).lower⟩

def half17x2 : Region geometry :=
  let maskBits : ℕ := 0xc000000100000000010000000010000001000000000000000082000
  ⟨⟨-1,1,-1⟩,v11,maskBits,(half17x1.extend v11 maskBits [13,112,218,219] (by decide +kernel)).lower⟩

def half18x0 : Region geometry :=
  let maskBits : ℕ := 0x400000000000000000000000000000000000000000000000000000080000000000000
  ⟨⟨1,-1,0⟩,v36,maskBits,(region geometry ⟨1,-1,0⟩ v36 maskBits [55,274] (by decide +kernel)).lower⟩

def half18x1 : Region geometry :=
  let maskBits : ℕ := 0x400000020000000000000800000000008000000000000000800000080000000000000
  ⟨⟨1,-1,0⟩,v54,maskBits,(half18x0.extend v54 maskBits [83,147,191,245] (by decide +kernel)).lower⟩

def half18x2 : Region geometry :=
  let maskBits : ℕ := 0x10400004020001010000010800000000008000000001000000800000080000000000000
  ⟨⟨1,-1,0⟩,v141,maskBits,(half18x1.extend v141 maskBits [108,196,220,228,254,280] (by decide +kernel)).lower⟩

def half18x3 : Region geometry :=
  let maskBits : ℕ := 0x10400004020001010000010800000000008000000001240000a20000099000000050000
  ⟨⟨1,-1,0⟩,v68,maskBits,(half18x2.extend v68 maskBits [16,18,48,51,52,77,81,102,105] (by decide +kernel)).lower⟩

def half18x4 : Region geometry :=
  let maskBits : ℕ := 0x10400004020001010000010800008020008000000001240000a20000099000000050000
  ⟨⟨1,-1,0⟩,v110,maskBits,(half18x3.extend v110 maskBits [161,171] (by decide +kernel)).lower⟩

def half19x0 : Region geometry :=
  let maskBits : ℕ := 0x400
  ⟨⟨-1,1,0⟩,v186,maskBits,(region geometry ⟨-1,1,0⟩ v186 maskBits [10] (by decide +kernel)).lower⟩

def half19x1 : Region geometry :=
  let maskBits : ℕ := 0x8000000000000000000000000000000000000002000000000000020000400
  ⟨⟨-1,1,0⟩,v56,maskBits,(half19x0.extend v56 maskBits [29,85,243] (by decide +kernel)).lower⟩

def half19x2 : Region geometry :=
  let maskBits : ℕ := 0x8000002000000000000000000000000000000002000000000000020000400
  ⟨⟨-1,1,0⟩,v140,maskBits,(half19x1.extend v140 maskBits [217] (by decide +kernel)).lower⟩

def half19x3 : Region geometry :=
  let maskBits : ℕ := 0x8000006000000480000000020000000020000002000000000000020000400
  ⟨⟨-1,1,0⟩,v122,maskBits,(half19x2.extend v122 maskBits [113,149,187,190,218] (by decide +kernel)).lower⟩

def half19x4 : Region geometry :=
  let maskBits : ℕ := 0x8000006000000480000000020000000020040002020000001000020000400
  ⟨⟨-1,1,0⟩,v183,maskBits,(half19x3.extend v183 maskBits [48,77,102] (by decide +kernel)).lower⟩

def half19x5 : Region geometry :=
  let maskBits : ℕ := 0x800080e000000480000000020000000030040002020000001000020000400
  ⟨⟨-1,1,0⟩,v72,maskBits,(half19x4.extend v72 maskBits [112,219,227] (by decide +kernel)).lower⟩

def half20x0 : Region geometry :=
  let maskBits : ℕ := 0x20000000000000000000000000000000000000000800000000000000000000
  ⟨⟨1,-1,-1⟩,v159,maskBits,(region geometry ⟨1,-1,-1⟩ v159 maskBits [83,245] (by decide +kernel)).lower⟩

def half20x1 : Region geometry :=
  let maskBits : ℕ := 0x20000000000000000000000000000000000000000800000000000000040000
  ⟨⟨1,-1,-1⟩,v13,maskBits,(half20x0.extend v13 maskBits [18] (by decide +kernel)).lower⟩

def half20x2 : Region geometry :=
  let maskBits : ℕ := 0x20000000000000000000000000000000000000000800000018000000040000
  ⟨⟨1,-1,-1⟩,v33,maskBits,(half20x1.extend v33 maskBits [51,52] (by decide +kernel)).lower⟩

def half20x3 : Region geometry :=
  let maskBits : ℕ := 0x20000000000000000000000000000000000200000800000018000000040000
  ⟨⟨1,-1,-1⟩,v68,maskBits,(half20x2.extend v68 maskBits [105] (by decide +kernel)).lower⟩

def half20x4 : Region geometry :=
  let maskBits : ℕ := 0x20000100000000000000000000000000000200000800000018000000040000
  ⟨⟨1,-1,-1⟩,v145,maskBits,(half20x3.extend v145 maskBits [224] (by decide +kernel)).lower⟩

def half20x5 : Region geometry :=
  let maskBits : ℕ := 0x20000100004000000000000000000000000200000800000018000000040000
  ⟨⟨1,-1,-1⟩,v130,maskBits,(half20x4.extend v130 maskBits [206] (by decide +kernel)).lower⟩

def half20x6 : Region geometry :=
  let maskBits : ℕ := 0x20400100004000000000000000000000000200000800000018000000040000
  ⟨⟨1,-1,-1⟩,v153,maskBits,(half20x5.extend v153 maskBits [238] (by decide +kernel)).lower⟩

def half20x7 : Region geometry :=
  let maskBits : ℕ := 0x1000020400100004000000000000000000000000200000800000018000000040000
  ⟨⟨1,-1,-1⟩,v170,maskBits,(half20x6.extend v170 maskBits [264] (by decide +kernel)).lower⟩

def half20x8 : Region geometry :=
  let maskBits : ℕ := 0x1000020400100204000000088030000000000200200000800000018000000840000
  ⟨⟨1,-1,-1⟩,v76,maskBits,(half20x7.extend v76 maskBits [23,117,160,161,171,175,213] (by decide +kernel)).lower⟩

def half20x9 : Region geometry :=
  let maskBits : ℕ := 0x1000020400100204000000088030000000800200242000821000019080000840000
  ⟨⟨1,-1,-1⟩,v88,maskBits,(half20x8.extend v88 maskBits [43,48,72,77,97,102,131] (by decide +kernel)).lower⟩

def half20x10 : Region geometry :=
  let maskBits : ℕ := 0x1000020400900204000000088030000000800200242000821000019080000840000
  ⟨⟨1,-1,-1⟩,v148,maskBits,(half20x9.extend v148 maskBits [227] (by decide +kernel)).lower⟩

def half20x11 : Region geometry :=
  let maskBits : ℕ := 0x10000a0400900204000000088030000000800200242000861000019080000840000
  ⟨⟨1,-1,-1⟩,v165,maskBits,(half20x10.extend v165 maskBits [78,247] (by decide +kernel)).lower⟩

def half20x12 : Region geometry :=
  let maskBits : ℕ := 0x1000010400a0410900204100000088030000000800200242000861000019080000840400
  ⟨⟨1,-1,-1⟩,v184,maskBits,(half20x11.extend v184 maskBits [10,200,232,258,284] (by decide +kernel)).lower⟩

def half21x0 : Region geometry :=
  let maskBits : ℕ := 0x100000000000000000000000000000000000000
  ⟨⟨-1,1,1⟩,v97,maskBits,(region geometry ⟨-1,1,1⟩ v97 maskBits [152] (by decide +kernel)).lower⟩

def half21x1 : Region geometry :=
  let maskBits : ℕ := 0x20000008000000080000000000100000000000000000000000000000000000000
  ⟨⟨-1,1,1⟩,v125,maskBits,(half21x0.extend v125 maskBits [199,231,257] (by decide +kernel)).lower⟩

def half21x2 : Region geometry :=
  let maskBits : ℕ := 0x20000008000000080000000000100000800000002000001000000080000000400
  ⟨⟨-1,1,1⟩,v7,maskBits,(half21x1.extend v7 maskBits [10,43,72,97,131] (by decide +kernel)).lower⟩

def half21x3 : Region geometry :=
  let maskBits : ℕ := 0x400000120000048000000480000000000100000800000002000001000000080000000400
  ⟨⟨-1,1,1⟩,v129,maskBits,(half21x2.extend v129 maskBits [202,234,260,286] (by decide +kernel)).lower⟩

def half21x4 : Region geometry :=
  let maskBits : ℕ := 0x400000120000048000000480000000000100000900000002000001000000080000000400
  ⟨⟨-1,1,1⟩,v84,maskBits,(half21x3.extend v84 maskBits [128] (by decide +kernel)).lower⟩

def half21x5 : Region geometry :=
  let maskBits : ℕ := 0x400000120000048000000480000000000100000900000002400001000000080000000400
  ⟨⟨-1,1,1⟩,v61,maskBits,(half21x4.extend v61 maskBits [94] (by decide +kernel)).lower⟩

def half21x6 : Region geometry :=
  let maskBits : ℕ := 0x400000120000048000000480000000000100000900000002400001200000080000000400
  ⟨⟨-1,1,1⟩,v44,maskBits,(half21x5.extend v44 maskBits [69] (by decide +kernel)).lower⟩

def half21x7 : Region geometry :=
  let maskBits : ℕ := 0x400000120000048000000480000000000100000900000002400001200000090000000400
  ⟨⟨-1,1,1⟩,v26,maskBits,(half21x6.extend v26 maskBits [40] (by decide +kernel)).lower⟩

def half21x8 : Region geometry :=
  let maskBits : ℕ := 0x1400000120000048000000480000000000100000900000002400001200000090000000400
  ⟨⟨-1,1,1⟩,v188,maskBits,(half21x7.extend v188 maskBits [288] (by decide +kernel)).lower⟩

def half21x9 : Region geometry :=
  let maskBits : ℕ := 0x1400000520000048000000480000000000100000900000002400001200000090000000400
  ⟨⟨-1,1,1⟩,v170,maskBits,(half21x8.extend v170 maskBits [262] (by decide +kernel)).lower⟩

def half21x10 : Region geometry :=
  let maskBits : ℕ := 0x1400000520000148000000480000000000100000900000002400001200000090000000400
  ⟨⟨-1,1,1⟩,v153,maskBits,(half21x9.extend v153 maskBits [236] (by decide +kernel)).lower⟩

def half21x11 : Region geometry :=
  let maskBits : ℕ := 0x1400000520000148000001480000000000100000900000002400001200000090000000400
  ⟨⟨-1,1,1⟩,v130,maskBits,(half21x10.extend v130 maskBits [204] (by decide +kernel)).lower⟩

def half21x12 : Region geometry :=
  let maskBits : ℕ := 0x1400000520000148000001480000000000100000980000002400001200000090000000400
  ⟨⟨-1,1,1⟩,v83,maskBits,(half21x11.extend v83 maskBits [127] (by decide +kernel)).lower⟩

def half21x13 : Region geometry :=
  let maskBits : ℕ := 0x1400000520000148000001480000000000100000980000002600001300000090000000400
  ⟨⟨-1,1,1⟩,v43,maskBits,(half21x12.extend v43 maskBits [68,93] (by decide +kernel)).lower⟩

def half21x14 : Region geometry :=
  let maskBits : ℕ := 0x1400000520000148000001480000000000100000980000002600001300000098000000400
  ⟨⟨-1,1,1⟩,v25,maskBits,(half21x13.extend v25 maskBits [39] (by decide +kernel)).lower⟩

def half21x15 : Region geometry :=
  let maskBits : ℕ := 0x1402000522000148200001480000000000100000980000002600001300000098000000400
  ⟨⟨-1,1,1⟩,v145,maskBits,(half21x14.extend v145 maskBits [225,253,277] (by decide +kernel)).lower⟩

def half21x16 : Region geometry :=
  let maskBits : ℕ := 0x1402000522000148200001488000000000100000980000002600001300000098000000400
  ⟨⟨-1,1,1⟩,v122,maskBits,(half21x15.extend v122 maskBits [195] (by decide +kernel)).lower⟩

def half21x17 : Region geometry :=
  let maskBits : ℕ := 0x1402000522000148200001488000000000100000980000042600021300000098000000400
  ⟨⟨-1,1,1⟩,v51,maskBits,(half21x16.extend v51 maskBits [77,102] (by decide +kernel)).lower⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial
