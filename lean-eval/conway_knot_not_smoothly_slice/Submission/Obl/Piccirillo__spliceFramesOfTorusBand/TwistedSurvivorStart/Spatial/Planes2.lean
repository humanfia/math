-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedSurvivorStart/Spatial/Planes2.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial.Edges

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def half5x0 : Region geometry :=
  let maskBits : ℕ := 0x200000000000000000000000000000000000000000000
  ⟨⟨0,0,-1⟩,v112,maskBits,(region geometry ⟨0,0,-1⟩ v112 maskBits [177] (by decide +kernel)).lower⟩

def half5x1 : Region geometry :=
  let maskBits : ℕ := 0x70000c400000000000000000000000000000000000000
  ⟨⟨0,0,-1⟩,v99,maskBits,(half5x0.extend v99 maskBits [154,158,159,176,178] (by decide +kernel)).lower⟩

def half5x2 : Region geometry :=
  let maskBits : ℕ := 0x20000070000c400000000000000000000000000000000000000
  ⟨⟨0,0,-1⟩,v128,maskBits,(half5x1.extend v128 maskBits [201] (by decide +kernel)).lower⟩

def half5x3 : Region geometry :=
  let maskBits : ℕ := 0x2000000020000070000c400000000000000000000000000000000000000
  ⟨⟨0,0,-1⟩,v151,maskBits,(half5x2.extend v151 maskBits [233] (by decide +kernel)).lower⟩

def half5x4 : Region geometry :=
  let maskBits : ℕ := 0x8000002000000020000070000c400000000000000000000000000000000000000
  ⟨⟨0,0,-1⟩,v168,maskBits,(half5x3.extend v168 maskBits [259] (by decide +kernel)).lower⟩

def half5x5 : Region geometry :=
  let maskBits : ℕ := 0x8000002000000020000070000c400000000000000000000000000000000000100
  ⟨⟨0,0,-1⟩,v6,maskBits,(half5x4.extend v6 maskBits [8] (by decide +kernel)).lower⟩

def half5x6 : Region geometry :=
  let maskBits : ℕ := 0x8000002000000020000070000c400000000000000000000000000010000000100
  ⟨⟨0,0,-1⟩,v26,maskBits,(half5x5.extend v26 maskBits [40] (by decide +kernel)).lower⟩

def half5x7 : Region geometry :=
  let maskBits : ℕ := 0x8000002000000020000070000c400000000000000000000200000010000000100
  ⟨⟨0,0,-1⟩,v44,maskBits,(half5x6.extend v44 maskBits [69] (by decide +kernel)).lower⟩

def half5x8 : Region geometry :=
  let maskBits : ℕ := 0x8000002000000020000070000c400000000000000400000200000010000000100
  ⟨⟨0,0,-1⟩,v61,maskBits,(half5x7.extend v61 maskBits [94] (by decide +kernel)).lower⟩

def half5x9 : Region geometry :=
  let maskBits : ℕ := 0x80000020000000a0000070000c400000000000000400000200000010000000100
  ⟨⟨0,0,-1⟩,v130,maskBits,(half5x8.extend v130 maskBits [203] (by decide +kernel)).lower⟩

def half5x10 : Region geometry :=
  let maskBits : ℕ := 0x800000a0000000a0000070000c400000000000000400000200000010000000100
  ⟨⟨0,0,-1⟩,v153,maskBits,(half5x9.extend v153 maskBits [235] (by decide +kernel)).lower⟩

def half5x11 : Region geometry :=
  let maskBits : ℕ := 0x2800000a0000000a0000070000c400000000000000400000200000010000000100
  ⟨⟨0,0,-1⟩,v170,maskBits,(half5x10.extend v170 maskBits [261] (by decide +kernel)).lower⟩

def half5x12 : Region geometry :=
  let maskBits : ℕ := 0x14000007800001e0000000a0000070210c400000100000000400000200000010000000100
  ⟨⟨0,0,-1⟩,v188,maskBits,(half5x11.extend v188 maskBits [128,164,169,234,236,260,262,286,288] (by decide +kernel)).lower⟩

def half5x13 : Region geometry :=
  let maskBits : ℕ := 0x16000007800001e0000301e0000078ff3c400000380600000e00000700000038000000100
  ⟨⟨0,0,-1⟩,v135,maskBits,(half5x12.extend v135 maskBits [39,41,68,70,93,95,117,118,127,129,160,161,165,166,167,168,170,171,175,202,204,212,213,285] (by decide +kernel)).lower⟩

def half5x14 : Region geometry :=
  let maskBits : ℕ := 0x16000807800001e0000301e0000078ff3c400000380600000e00000700000038000000100
  ⟨⟨0,0,-1⟩,v176,maskBits,(half5x13.extend v176 maskBits [271] (by decide +kernel)).lower⟩

def half5x15 : Region geometry :=
  let maskBits : ℕ := 0x16000807800001e0000341e0100078ff3c404000382600000e00000700100038002000100
  ⟨⟨0,0,-1⟩,v93,maskBits,(half5x14.extend v93 maskBits [25,56,121,146,192,210] (by decide +kernel)).lower⟩

def half5x16 : Region geometry :=
  let maskBits : ℕ := 0x16000807800001e0000341e0100078ff3c404000382e00000e00000780100038002000120
  ⟨⟨0,0,-1⟩,v3,maskBits,(half5x15.extend v3 maskBits [5,67,119] (by decide +kernel)).lower⟩

def half5x17 : Region geometry :=
  let maskBits : ℕ := 0x16000807800001e0000341e0100078ff3c404000382e00000e0000078010003a002800120
  ⟨⟨0,0,-1⟩,v23,maskBits,(half5x16.extend v23 maskBits [23,37] (by decide +kernel)).lower⟩

def half5x18 : Region geometry :=
  let maskBits : ℕ := 0x16000807800001e0000355e0100078ff3c4040003a6e00000e8000078010003a002800120
  ⟨⟨0,0,-1⟩,v132,maskBits,(half5x17.extend v132 maskBits [91,122,125,206,208] (by decide +kernel)).lower⟩

def half5x19 : Region geometry :=
  let maskBits : ℕ := 0x96000827800009e000037de0100078ff3c4040003aee00000ea00007a010003a002800124
  ⟨⟨0,0,-1⟩,v2,maskBits,(half5x18.extend v2 maskBits [2,65,89,123,207,209,239,265,291] (by decide +kernel)).lower⟩

def half5x20 : Region geometry :=
  let maskBits : ℕ := 0x9600083780001de000037de0100078ff3c4040003aee00000eb00007a030003a002800124
  ⟨⟨0,0,-1⟩,v38,maskBits,(half5x19.extend v38 maskBits [57,88,238,240,264] (by decide +kernel)).lower⟩

def half5x21 : Region geometry :=
  let maskBits : ℕ := 0x9600083780001de00003fde0100078ff3c4040003afe00000eb00007a030003a402800124
  ⟨⟨0,0,-1⟩,v22,maskBits,(half5x20.extend v22 maskBits [34,120,211] (by decide +kernel)).lower⟩

def half5x22 : Region geometry :=
  let maskBits : ℕ := 0x9600083780001de00003fde0100078ff3c4040003aff00000eb00007a030003a402800124
  ⟨⟨0,0,-1⟩,v75,maskBits,(half5x21.extend v75 maskBits [116] (by decide +kernel)).lower⟩

def half5x23 : Region geometry :=
  let maskBits : ℕ := 0x9600083780001de00103fde0100078ff3c4040003aff00000eb00007a030003a402800124
  ⟨⟨0,0,-1⟩,v141,maskBits,(half5x22.extend v141 maskBits [220] (by decide +kernel)).lower⟩

def half5x24 : Region geometry :=
  let maskBits : ℕ := 0x96000c3780001de01b03fde0180078ff3c40c0003aff05200eb00007a071003a402880124
  ⟨⟨0,0,-1⟩,v72,maskBits,(half5x23.extend v72 maskBits [19,52,58,105,108,110,147,191,221,223,224,270] (by decide +kernel)).lower⟩

def half5x25 : Region geometry :=
  let maskBits : ℕ := 0x96000c3780031de01b03fde0180078ff3c40c0003aff05200eb18007a071003a402880124
  ⟨⟨0,0,-1⟩,v158,maskBits,(half5x24.extend v158 maskBits [83,84,244,245] (by decide +kernel)).lower⟩

def half5x26 : Region geometry :=
  let maskBits : ℕ := 0x96000c3780031de01b03fde0180078ff3c40c0003aff05200eb18007a071003a402890124
  ⟨⟨0,0,-1⟩,v11,maskBits,(half5x25.extend v11 maskBits [16] (by decide +kernel)).lower⟩

def half5x27 : Region geometry :=
  let maskBits : ℕ := 0x96000c3780031de01b83fde0180078ff3c40c0003aff05242eb18217a07110ba402892524
  ⟨⟨0,0,-1⟩,v65,maskBits,(half5x26.extend v65 maskBits [10,13,43,48,72,77,97,102,219] (by decide +kernel)).lower⟩

def half6x0 : Region geometry :=
  let maskBits : ℕ := 0x100000000
  ⟨⟨1,1,1⟩,v22,maskBits,(region geometry ⟨1,1,1⟩ v22 maskBits [32] (by decide +kernel)).lower⟩

def half6x1 : Region geometry :=
  let maskBits : ℕ := 0xc0000002000000000000001000000000000000000000100000000
  ⟨⟨1,1,1⟩,v117,maskBits,(half6x0.extend v117 maskBits [120,181,210,211] (by decide +kernel)).lower⟩

def half6x2 : Region geometry :=
  let maskBits : ℕ := 0x80000020000008000000c8000002000000000000001000000000000000000000100000000
  ⟨⟨1,1,1⟩,v132,maskBits,(half6x1.extend v132 maskBits [207,239,265,291] (by decide +kernel)).lower⟩

def half6x3 : Region geometry :=
  let maskBits : ℕ := 0x80000020000008000000c8000002000000000000009000000000000000000000100000000
  ⟨⟨1,1,1⟩,v81,maskBits,(half6x2.extend v81 maskBits [123] (by decide +kernel)).lower⟩

def half6x4 : Region geometry :=
  let maskBits : ℕ := 0x80000020000008000000c8000002000000000000009000000020000020000000100000000
  ⟨⟨1,1,1⟩,v41,maskBits,(half6x3.extend v41 maskBits [65,89] (by decide +kernel)).lower⟩

def half6x5 : Region geometry :=
  let maskBits : ℕ := 0x80000020000008000000c8000002000000000000009000000020000020000000900000000
  ⟨⟨1,1,1⟩,v23,maskBits,(half6x4.extend v23 maskBits [35] (by decide +kernel)).lower⟩

def half6x6 : Region geometry :=
  let maskBits : ℕ := 0x80020020020008002000c8008002000000000000009000000020000020000000900000000
  ⟨⟨1,1,1⟩,v123,maskBits,(half6x5.extend v123 maskBits [195,225,253,277] (by decide +kernel)).lower⟩

def half6x7 : Region geometry :=
  let maskBits : ℕ := 0x80020020020008002000c8008002000000000100009000000020000020000000900000000
  ⟨⟨1,1,1⟩,v90,maskBits,(half6x6.extend v90 maskBits [140] (by decide +kernel)).lower⟩

def half6x8 : Region geometry :=
  let maskBits : ℕ := 0x80020020020008002000c8008002000000000100009000100020000020000000900000000
  ⟨⟨1,1,1⟩,v67,maskBits,(half6x7.extend v67 maskBits [104] (by decide +kernel)).lower⟩

def half6x9 : Region geometry :=
  let maskBits : ℕ := 0x80020020020008002000c8008002000000000100009000100020100020000000900000000
  ⟨⟨1,1,1⟩,v50,maskBits,(half6x8.extend v50 maskBits [80] (by decide +kernel)).lower⟩

def half6x10 : Region geometry :=
  let maskBits : ℕ := 0x180030060028058003800f800c00200000000030000f000700034300028008002d00040024
  ⟨⟨1,1,1⟩,v6,maskBits,(half6x9.extend v6 maskBits [2,5,18,34,37,51,63,81,86,88,105,106,121,122,141,194,208,209,223,224,240,242,251,266,276,292] (by decide +kernel)).lower⟩

def half6x11 : Region geometry :=
  let maskBits : ℕ := 0x180130060028058003800f800c00200000000030000f000700034300028008002d00040024
  ⟨⟨1,1,1⟩,v182,maskBits,(half6x10.extend v182 maskBits [280] (by decide +kernel)).lower⟩

def half6x12 : Region geometry :=
  let maskBits : ℕ := 0x180130060068058013800f801c00200000000038000f00078003438002800a002d00040024
  ⟨⟨1,1,1⟩,v31,maskBits,(half6x11.extend v31 maskBits [49,79,103,139,196,228,254] (by decide +kernel)).lower⟩

def half6x13 : Region geometry :=
  let maskBits : ℕ := 0x180130060068058013800f801c00200000000038000f00078003438002800a002d00050024
  ⟨⟨1,1,1⟩,v11,maskBits,(half6x12.extend v11 maskBits [16] (by decide +kernel)).lower⟩

def half6x14 : Region geometry :=
  let maskBits : ℕ := 0x1841300610680584138c0f841c00200000000038000f01078003438002800a002d00050024
  ⟨⟨1,1,1⟩,v128,maskBits,(half6x13.extend v128 maskBits [112,202,218,219,234,260,286] (by decide +kernel)).lower⟩

def half6x15 : Region geometry :=
  let maskBits : ℕ := 0x1841300610680584138c0f841c00200000000038010f03878003438002800a002d00050024
  ⟨⟨1,1,1⟩,v85,maskBits,(half6x14.extend v85 maskBits [111,113,128] (by decide +kernel)).lower⟩

def half6x16 : Region geometry :=
  let maskBits : ℕ := 0x1841300610680584138c0f841c00200000000038010f03878043438002800a002d00050024
  ⟨⟨1,1,1⟩,v62,maskBits,(half6x15.extend v62 maskBits [94] (by decide +kernel)).lower⟩

def half6x17 : Region geometry :=
  let maskBits : ℕ := 0x1841300610680584138c0f841c00200000000038010f03878043438022800a002d00050024
  ⟨⟨1,1,1⟩,v45,maskBits,(half6x16.extend v45 maskBits [69] (by decide +kernel)).lower⟩

def half6x18 : Region geometry :=
  let maskBits : ℕ := 0x1841300610680584138c0f841c00200000000038010f03878043438022800a012d40050024
  ⟨⟨1,1,1⟩,v27,maskBits,(half6x17.extend v27 maskBits [30,40] (by decide +kernel)).lower⟩

def half6x19 : Region geometry :=
  let maskBits : ℕ := 0x1841300610680584138c0f8c1c00200000000038010f03878043438022800a012d40050124
  ⟨⟨1,1,1⟩,v7,maskBits,(half6x18.extend v7 maskBits [8,203] (by decide +kernel)).lower⟩

def half6x20 : Region geometry :=
  let maskBits : ℕ := 0x1843300610680584138c0f8c1c00200000000038010f03878043438022800a012d40050124
  ⟨⟨1,1,1⟩,v183,maskBits,(half6x19.extend v183 maskBits [281] (by decide +kernel)).lower⟩

def half6x21 : Region geometry :=
  let maskBits : ℕ := 0x1843300610e80584138c0f8c1c00200000000038010f03878043438022800a012d40050124
  ⟨⟨1,1,1⟩,v165,maskBits,(half6x20.extend v165 maskBits [255] (by decide +kernel)).lower⟩

def half6x22 : Region geometry :=
  let maskBits : ℕ := 0x1843300610e80584338c0f8c1c00200000000038010f03878043438022800a012d40050124
  ⟨⟨1,1,1⟩,v148,maskBits,(half6x21.extend v148 maskBits [229] (by decide +kernel)).lower⟩

def half6x23 : Region geometry :=
  let maskBits : ℕ := 0x1843300610e80584338c0f8c1c00200000000038090f03878243438122800a092d40050124
  ⟨⟨1,1,1⟩,v30,maskBits,(half6x22.extend v30 maskBits [43,72,97,131] (by decide +kernel)).lower⟩

def half7x0 : Region geometry :=
  let maskBits : ℕ := 0x80000000000000000000000000000000000000000000000000000000000000000000
  ⟨⟨-1,-1,-1⟩,v177,maskBits,(region geometry ⟨-1,-1,-1⟩ v177 maskBits [271] (by decide +kernel)).lower⟩

def half7x1 : Region geometry :=
  let maskBits : ℕ := 0x80000000000000000080000000000000000000000000000000000000000000000000
  ⟨⟨-1,-1,-1⟩,v125,maskBits,(half7x0.extend v125 maskBits [199] (by decide +kernel)).lower⟩

def half7x2 : Region geometry :=
  let maskBits : ℕ := 0x80020080008000000080000000000000000000000000000000000000000000000000
  ⟨⟨-1,-1,-1⟩,v165,maskBits,(half7x1.extend v165 maskBits [231,247,257] (by decide +kernel)).lower⟩

def half7x3 : Region geometry :=
  let maskBits : ℕ := 0x80020080008000600080000000000000000800100002000001000000080000000400
  ⟨⟨-1,-1,-1⟩,v85,maskBits,(half7x2.extend v85 maskBits [10,43,72,97,116,131,213,214] (by decide +kernel)).lower⟩

def half7x4 : Region geometry :=
  let maskBits : ℕ := 0x80020080008000600080100000000000000800100002000001000000080000000400
  ⟨⟨-1,-1,-1⟩,v118,maskBits,(half7x3.extend v118 maskBits [188] (by decide +kernel)).lower⟩

def half7x5 : Region geometry :=
  let maskBits : ℕ := 0x80020080008010600080900000000018000800104002000001000000080000000400
  ⟨⟨-1,-1,-1⟩,v71,maskBits,(half7x4.extend v71 maskBits [110,147,148,191,220] (by decide +kernel)).lower⟩

def half7x6 : Region geometry :=
  let maskBits : ℕ := 0x8002008000801c600080900000000018000800114002000001000000080000002400
  ⟨⟨-1,-1,-1⟩,v11,maskBits,(half7x5.extend v11 maskBits [13,112,218,219] (by decide +kernel)).lower⟩

def half7x7 : Region geometry :=
  let maskBits : ℕ := 0x8002008000801c600080900000000018000800114002000001000200080000002400
  ⟨⟨-1,-1,-1⟩,v38,maskBits,(half7x6.extend v38 maskBits [57] (by decide +kernel)).lower⟩

def half7x8 : Region geometry :=
  let maskBits : ℕ := 0xc002009000801c600080900000000018000800114002001001000200080000002400
  ⟨⟨-1,-1,-1⟩,v158,maskBits,(half7x7.extend v158 maskBits [84,244,270] (by decide +kernel)).lower⟩

def half7x9 : Region geometry :=
  let maskBits : ℕ := 0xc002009000801c600080900000000018000800114002001001000200082000002420
  ⟨⟨-1,-1,-1⟩,v23,maskBits,(half7x8.extend v23 maskBits [5,37] (by decide +kernel)).lower⟩

def half7x10 : Region geometry :=
  let maskBits : ℕ := 0xa0000c2820090a0801c604080900000000018000824114002081001080200082000002420
  ⟨⟨-1,-1,-1⟩,v80,maskBits,(half7x9.extend v80 maskBits [67,91,122,125,206,237,239,263,265,289,291] (by decide +kernel)).lower⟩

def half7x11 : Region geometry :=
  let maskBits : ℕ := 0xa0000ee820094a0801c60408090000000001800082411400208500108ca00082000002420
  ⟨⟨-1,-1,-1⟩,v174,maskBits,(half7x10.extend v174 maskBits [59,62,63,86,242,266,267,269] (by decide +kernel)).lower⟩

def half8x0 : Region geometry :=
  let maskBits : ℕ := 0x1000000000000000000000000000000000000000000
  ⟨⟨1,1,0⟩,v108,maskBits,(region geometry ⟨1,1,0⟩ v108 maskBits [168] (by decide +kernel)).lower⟩

def half8x1 : Region geometry :=
  let maskBits : ℕ := 0x1000000400000100000001000000001000000000000000000000000000000000000000000
  ⟨⟨1,1,0⟩,v188,maskBits,(half8x0.extend v188 maskBits [204,236,262,288] (by decide +kernel)).lower⟩

def half8x2 : Region geometry :=
  let maskBits : ℕ := 0x1000000400000100000001000000001000000000000000000000400000000000000000000
  ⟨⟨1,1,0⟩,v53,maskBits,(half8x1.extend v53 maskBits [82] (by decide +kernel)).lower⟩

def half8x3 : Region geometry :=
  let maskBits : ℕ := 0x1000000400000100000001000000001100000000000000000000400000000000000000000
  ⟨⟨1,1,0⟩,v103,maskBits,(half8x2.extend v103 maskBits [164] (by decide +kernel)).lower⟩

def half8x4 : Region geometry :=
  let maskBits : ℕ := 0x1000000400000100040001000000001100000000000002000000400000000000000000000
  ⟨⟨1,1,0⟩,v142,maskBits,(half8x3.extend v142 maskBits [109,222] (by decide +kernel)).lower⟩

def half8x5 : Region geometry :=
  let maskBits : ℕ := 0x1000000400000100040201000000001100000000000002000000400000200000000000000
  ⟨⟨1,1,0⟩,v137,maskBits,(half8x4.extend v137 maskBits [57,213] (by decide +kernel)).lower⟩

def half9x0 : Region geometry :=
  let maskBits : ℕ := 0x40000000000000000000000000000000000
  ⟨⟨-1,-1,0⟩,v97,maskBits,(region geometry ⟨-1,-1,0⟩ v97 maskBits [138] (by decide +kernel)).lower⟩

def half9x1 : Region geometry :=
  let maskBits : ℕ := 0x80000000000000000000000000040000000000000000000000000000000000
  ⟨⟨-1,-1,0⟩,v159,maskBits,(half9x0.extend v159 maskBits [247] (by decide +kernel)).lower⟩

def half9x2 : Region geometry :=
  let maskBits : ℕ := 0x80000000000000000000000000040000000000000000000200000000000000
  ⟨⟨-1,-1,0⟩,v36,maskBits,(half9x1.extend v36 maskBits [57] (by decide +kernel)).lower⟩

def half9x3 : Region geometry :=
  let maskBits : ℕ := 0x80000000200000000000000000040000100000000000000200000000000000
  ⟨⟨-1,-1,0⟩,v77,maskBits,(half9x2.extend v77 maskBits [116,213] (by decide +kernel)).lower⟩

def half10x0 : Region geometry :=
  let maskBits : ℕ := 0x400000100000040000000400000000000000000100000000400000200000010000000100
  ⟨⟨1,1,-1⟩,v187,maskBits,(region geometry ⟨1,1,-1⟩ v187 maskBits [8,40,69,94,128,202,234,260,286] (by decide +kernel)).lower⟩

def half10x1 : Region geometry :=
  let maskBits : ℕ := 0x1400000500000140000001400000005e00000000180000000400000200000010000000100
  ⟨⟨1,1,-1⟩,v188,maskBits,(half10x0.extend v188 maskBits [127,165,166,167,168,170,204,236,262,288] (by decide +kernel)).lower⟩

def half10x2 : Region geometry :=
  let maskBits : ℕ := 0x1400000500000140000061400000045e00000000182000000400000200000010000000100
  ⟨⟨1,1,-1⟩,v80,maskBits,(half10x1.extend v80 maskBits [121,174,209,210] (by decide +kernel)).lower⟩

def half10x3 : Region geometry :=
  let maskBits : ℕ := 0x3400000d000003400000e3400000045e000000001c3000000500000240000014000000100
  ⟨⟨1,1,-1⟩,v189,maskBits,(half10x2.extend v189 maskBits [38,66,92,120,126,205,211,237,263,289] (by decide +kernel)).lower⟩

def half10x4 : Region geometry :=
  let maskBits : ℕ := 0x3400000d000003400000e3400000045e000000001c3000000500200240010014000000100
  ⟨⟨1,1,-1⟩,v52,maskBits,(half10x3.extend v52 maskBits [52,81] (by decide +kernel)).lower⟩

def half10x5 : Region geometry :=
  let maskBits : ℕ := 0x3400000d000003400000e3600000045e000000001c3000000500200240010014000000100
  ⟨⟨1,1,-1⟩,v127,maskBits,(half10x4.extend v127 maskBits [201] (by decide +kernel)).lower⟩

def half10x6 : Region geometry :=
  let maskBits : ℕ := 0x3400000d000003600000e3600000045e000000001c3000000500200240010014000000100
  ⟨⟨1,1,-1⟩,v150,maskBits,(half10x5.extend v150 maskBits [233] (by decide +kernel)).lower⟩

def half10x7 : Region geometry :=
  let maskBits : ℕ := 0x3400000d800003600000e3600000045e000000001c3000000500200240010014000000100
  ⟨⟨1,1,-1⟩,v167,maskBits,(half10x6.extend v167 maskBits [259] (by decide +kernel)).lower⟩

def half10x8 : Region geometry :=
  let maskBits : ℕ := 0x3400080d800003600000e3600000045e000000001c3000000501a00240010014000000100
  ⟨⟨1,1,-1⟩,v54,maskBits,(half10x7.extend v54 maskBits [83,84,271] (by decide +kernel)).lower⟩

def half10x9 : Region geometry :=
  let maskBits : ℕ := 0x3400080d800303600000e3600000045e000000001c3000000501a00240010014000000100
  ⟨⟨1,1,-1⟩,v159,maskBits,(half10x8.extend v159 maskBits [244,245] (by decide +kernel)).lower⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial
