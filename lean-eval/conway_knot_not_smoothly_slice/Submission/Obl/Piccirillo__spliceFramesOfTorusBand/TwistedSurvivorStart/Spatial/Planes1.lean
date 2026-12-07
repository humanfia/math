-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedSurvivorStart/Spatial/Planes1.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial.Edges

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def half2x0 : Region geometry :=
  let maskBits : ℕ := 0x200000080000020000000200000000000000000000000000000000000000000000000000
  ⟨⟨0,1,0⟩,v186,maskBits,(region geometry ⟨0,1,0⟩ v186 maskBits [201,233,259,285] (by decide +kernel)).lower⟩

def half2x1 : Region geometry :=
  let maskBits : ℕ := 0x200000080000020000000200000088030000000200000000800000400000020000000000
  ⟨⟨0,1,0⟩,v104,maskBits,(half2x0.extend v104 maskBits [41,70,95,129,160,161,171,175] (by decide +kernel)).lower⟩

def half2x2 : Region geometry :=
  let maskBits : ℕ := 0x200000080000020000000200000188038000000200000000800000400000020080000000
  ⟨⟨0,1,0⟩,v20,maskBits,(half2x1.extend v20 maskBits [31,159,176] (by decide +kernel)).lower⟩

def half2x3 : Region geometry :=
  let maskBits : ℕ := 0xa000002800000a0000100a0000018a138000000300000000c00000600000030080000100
  ⟨⟨0,1,0⟩,v188,maskBits,(half2x2.extend v188 maskBits [8,40,69,94,128,164,169,203,212,235,261,287] (by decide +kernel)).lower⟩

def half2x4 : Region geometry :=
  let maskBits : ℕ := 0xa000002800000a0000180a000001ca138000000301800000c00000600000030080000100
  ⟨⟨0,1,0⟩,v79,maskBits,(half2x3.extend v79 maskBits [119,120,174,211] (by decide +kernel)).lower⟩

def half2x5 : Region geometry :=
  let maskBits : ℕ := 0x3e00000f800003e0000183e000001cff380000003c1c00000f000007c0000030080000100
  ⟨⟨0,1,0⟩,v189,maskBits,(half2x4.extend v189 maskBits [66,67,68,92,93,118,126,127,165,166,167,168,170,202,204,205,234,236,237,260,262,263,286,288,289] (by decide +kernel)).lower⟩

def half2x6 : Region geometry :=
  let maskBits : ℕ := 0x3e00000f800003e0000383e000007cff3c0000003c1c00000f000007c2000030080000100
  ⟨⟨0,1,0⟩,v114,maskBits,(half2x5.extend v114 maskBits [61,158,177,178,213] (by decide +kernel)).lower⟩

def half2x7 : Region geometry :=
  let maskBits : ℕ := 0x9be00035f8000d7e00003d7e000007cff3e0000003e7e00000f960007d380003e580000124
  ⟨⟨0,1,0⟩,v191,maskBits,(half2x6.extend v191 maskBits [2,5,32,34,37,38,39,59,60,64,85,86,88,91,117,121,122,125,157,206,208,210,238,240,242,243,264,266,268,269,291,292,295] (by decide +kernel)).lower⟩

def half2x8 : Region geometry :=
  let maskBits : ℕ := 0x9be0103ff8000d7e00003d7e000007cff3e0000003e7e00000f960007d380003e580000124
  ⟨⟨0,1,0⟩,v180,maskBits,(half2x7.extend v180 maskBits [265,267,276] (by decide +kernel)).lower⟩

def half2x9 : Region geometry :=
  let maskBits : ℕ := 0x9be0103ff8080dfe01003dfe000007cff3e0000003e7e00000f960007d380003e580000124
  ⟨⟨0,1,0⟩,v145,maskBits,(half2x8.extend v145 maskBits [207,224,239,251] (by decide +kernel)).lower⟩

def half2x10 : Region geometry :=
  let maskBits : ℕ := 0x9be0103ff8080dfe01003dfe040007cff3e0000003e7e00000f960007d380003e580000124
  ⟨⟨0,1,0⟩,v122,maskBits,(half2x9.extend v122 maskBits [194] (by decide +kernel)).lower⟩

def half2x11 : Region geometry :=
  let maskBits : ℕ := 0x9be0103ff8080dfe01003ffe040007cff3e0002003efe00000f960007d380003e580000124
  ⟨⟨0,1,0⟩,v92,maskBits,(half2x10.extend v92 maskBits [123,141,209] (by decide +kernel)).lower⟩

def half2x12 : Region geometry :=
  let maskBits : ℕ := 0x9be0103ff8080dfe01003ffe040007cff3e0002003efe00200f960007d380003e580000124
  ⟨⟨0,1,0⟩,v69,maskBits,(half2x11.extend v69 maskBits [105] (by decide +kernel)).lower⟩

def half2x13 : Region geometry :=
  let maskBits : ℕ := 0x9be0103ff8080dfe01003ffe040007cff3e0002003efe00200f962007d380003e580000124
  ⟨⟨0,1,0⟩,v52,maskBits,(half2x12.extend v52 maskBits [81] (by decide +kernel)).lower⟩

def half2x14 : Region geometry :=
  let maskBits : ℕ := 0x9be0103ff8080dfe01003ffe040007cff3e0002003efe00200fb62007ff80803edc0000124
  ⟨⟨0,1,0⟩,v34,maskBits,(half2x13.extend v34 maskBits [30,35,51,62,63,65,89] (by decide +kernel)).lower⟩

def half2x15 : Region geometry :=
  let maskBits : ℕ := 0x9be0103ff8080dfe01803ffe040007cff3e0002003efe00200fb62007ff80803ede0880124
  ⟨⟨0,1,0⟩,v18,maskBits,(half2x14.extend v18 maskBits [19,23,29,223] (by decide +kernel)).lower⟩

def half2x16 : Region geometry :=
  let maskBits : ℕ := 0x9be0303ff8280dfe03803ffe0c0007cff3e0002003efe00200fb62007ff80803ede08c0124
  ⟨⟨0,1,0⟩,v181,maskBits,(half2x15.extend v181 maskBits [18,195,225,253,277] (by decide +kernel)).lower⟩

def half2x17 : Region geometry :=
  let maskBits : ℕ := 0x9be0303ff8280dfe03803ffe0c0007cff3e1002003efe00200fb62007ff80803ede08c0124
  ⟨⟨0,1,0⟩,v97,maskBits,(half2x16.extend v97 maskBits [152] (by decide +kernel)).lower⟩

def half2x18 : Region geometry :=
  let maskBits : ℕ := 0x9be0307ff8280dfe0380bffe0c1837cff3e1f02003efe80200fb66007ff80803ede08c0124
  ⟨⟨0,1,0⟩,v53,maskBits,(half2x17.extend v53 maskBits [82,115,148,149,150,151,180,181,187,188,215,270] (by decide +kernel)).lower⟩

def half2x19 : Region geometry :=
  let maskBits : ℕ := 0x9be0307ff8280dfe03bafffe0c1837cff3e5f02003eff8d200fb66007ffc0803edec8c0124
  ⟨⟨0,1,0⟩,v17,maskBits,(half2x18.extend v17 maskBits [26,27,58,108,110,111,116,154,214,217,219,220,221] (by decide +kernel)).lower⟩

def half3x0 : Region geometry :=
  let maskBits : ℕ := 0x40000010000004000000040000000000000002000000000000000000000000001000000
  ⟨⟨0,-1,0⟩,v184,maskBits,(region geometry ⟨0,-1,0⟩ v184 maskBits [24,133,198,230,256,282] (by decide +kernel)).lower⟩

def half3x1 : Region geometry :=
  let maskBits : ℕ := 0x60000018000006000000060000000000000006000000010000008000000400001002000
  ⟨⟨0,-1,0⟩,v182,maskBits,(half3x0.extend v182 maskBits [13,46,75,100,134,197,229,255,281] (by decide +kernel)).lower⟩

def half3x2 : Region geometry :=
  let maskBits : ℕ := 0x60000018000006010000060000000000000006000000010000008000000400001002000
  ⟨⟨0,-1,0⟩,v142,maskBits,(half3x1.extend v142 maskBits [220] (by decide +kernel)).lower⟩

def half3x3 : Region geometry :=
  let maskBits : ℕ := 0x6000001802000601c000060000000000000006000010010000808000000400001002000
  ⟨⟨0,-1,0⟩,v53,maskBits,(half3x2.extend v53 maskBits [83,112,218,219,245] (by decide +kernel)).lower⟩

def half3x4 : Region geometry :=
  let maskBits : ℕ := 0x600000180a000601c000060800000000000006000010010000808000000400001002000
  ⟨⟨0,-1,0⟩,v120,maskBits,(half3x3.extend v120 maskBits [191,247] (by decide +kernel)).lower⟩

def half3x5 : Region geometry :=
  let maskBits : ℕ := 0x600000180a000601c000060800000000000006000050010000808000000400001002000
  ⟨⟨0,-1,0⟩,v75,maskBits,(half3x4.extend v75 maskBits [114] (by decide +kernel)).lower⟩

def half3x6 : Region geometry :=
  let maskBits : ℕ := 0x600800180a000601c000060800000000000006000050010000808000000400001002000
  ⟨⟨0,-1,0⟩,v176,maskBits,(half3x5.extend v176 maskBits [271] (by decide +kernel)).lower⟩

def half3x7 : Region geometry :=
  let maskBits : ℕ := 0x7048001c0a000701d00007098700000007808600007c090000888000102400001002000
  ⟨⟨0,-1,0⟩,v181,maskBits,(half3x6.extend v181 maskBits [49,56,79,103,110,111,113,139,147,148,149,150,180,181,182,187,188,196,216,228,254,274,280] (by decide +kernel)).lower⟩

def half3x8 : Region geometry :=
  let maskBits : ℕ := 0x79e8001c9a00079fd00007598700000007c2c600007f6d0000ee80001bb4000019d2000
  ⟨⟨0,-1,0⟩,v180,maskBits,(half3x7.extend v180 maskBits [16,18,19,20,23,48,51,52,53,55,77,78,81,82,102,105,106,108,109,138,141,146,192,194,221,222,223,224,227,248,251,273,275,276,279] (by decide +kernel)).lower⟩

def half3x9 : Region geometry :=
  let maskBits : ℕ := 0x1007be8001c9a00079fd00007598700000007c2c600007f6d0000ee80001bb4000019d2000
  ⟨⟨0,-1,0⟩,v191,maskBits,(half3x8.extend v191 maskBits [277,292] (by decide +kernel)).lower⟩

def half3x10 : Region geometry :=
  let maskBits : ℕ := 0x1007be8401e9a00079fd00007598700000007c2c600007f6d0000ee80001bb4000019d2000
  ⟨⟨0,-1,0⟩,v173,maskBits,(half3x9.extend v173 maskBits [253,266] (by decide +kernel)).lower⟩

def half3x11 : Region geometry :=
  let maskBits : ℕ := 0x1007be8401e9a1007bfd00007598700000007c2c600007f6d0000ee80001bb4000019d2000
  ⟨⟨0,-1,0⟩,v156,maskBits,(half3x10.extend v156 maskBits [225,240] (by decide +kernel)).lower⟩

def half3x12 : Region geometry :=
  let maskBits : ℕ := 0x1007be8401e9a1007bfd01007d98700000007c3c600007f6d0000ee80001bb4000019d2000
  ⟨⟨0,-1,0⟩,v133,maskBits,(half3x11.extend v133 maskBits [140,195,208] (by decide +kernel)).lower⟩

def half3x13 : Region geometry :=
  let maskBits : ℕ := 0x1007be8401e9a1007bfd01007d98700000007c3c600407f7d0000ee80001bb4000019d2000
  ⟨⟨0,-1,0⟩,v81,maskBits,(half3x12.extend v81 maskBits [104,122] (by decide +kernel)).lower⟩

def half3x14 : Region geometry :=
  let maskBits : ℕ := 0x1007be8401e9a1007bfd01007d98700000007c3c600407f7d0010fe80001bb4000019d2000
  ⟨⟨0,-1,0⟩,v58,maskBits,(half3x13.extend v58 maskBits [80,88] (by decide +kernel)).lower⟩

def half3x15 : Region geometry :=
  let maskBits : ℕ := 0x1007be8401e9a1007bfd01007d98700000007c3c600407f7d0010fe80081bf4000019d2000
  ⟨⟨0,-1,0⟩,v41,maskBits,(half3x14.extend v41 maskBits [50,63] (by decide +kernel)).lower⟩

def half3x16 : Region geometry :=
  let maskBits : ℕ := 0x1007be8401e9a1007bfd01007d98700000007c3c600407f7d0010fe80081bf4004039fa000
  ⟨⟨0,-1,0⟩,v23,maskBits,(half3x15.extend v23 maskBits [15,17,25,34] (by decide +kernel)).lower⟩

def half3x17 : Region geometry :=
  let maskBits : ℕ := 0x1007bea401e9a1007bfd01007d98700000007c3c600407f7d0010fe80093bf4004039fa004
  ⟨⟨0,-1,0⟩,v175,maskBits,(half3x16.extend v175 maskBits [2,57,60,269] (by decide +kernel)).lower⟩

def half3x18 : Region geometry :=
  let maskBits : ℕ := 0x1807bee601e9b1807bfd01807d98700000007c3c600c07f7d0011fe80193bf4004039fa004
  ⟨⟨0,-1,0⟩,v189,maskBits,(half3x17.extend v189 maskBits [64,84,123,207,239,244,265,270,291] (by decide +kernel)).lower⟩

def half3x19 : Region geometry :=
  let maskBits : ℕ := 0x1807bef601e9bd807bfd01807d98700000017c3c600c07f7d0017fe80193bf4004039fa004
  ⟨⟨0,-1,0⟩,v157,maskBits,(half3x18.extend v157 maskBits [85,86,152,242,243,268] (by decide +kernel)).lower⟩

def half3x20 : Region geometry :=
  let maskBits : ℕ := 0x1807bef601e9bd807bfdb1807d98700000017c3c600c97f7d0017fe80193bf4004039fa004
  ⟨⟨0,-1,0⟩,v137,maskBits,(half3x19.extend v137 maskBits [116,119,212,213,215] (by decide +kernel)).lower⟩

def half4x0 : Region geometry :=
  let maskBits : ℕ := 0x30000000c0000000000000000000000000000000000000
  ⟨⟨0,0,1⟩,v117,maskBits,(region geometry ⟨0,0,1⟩ v117 maskBits [150,151,180,181] (by decide +kernel)).lower⟩

def half4x1 : Region geometry :=
  let maskBits : ℕ := 0x430000000c0040000000000000000000000000000000000
  ⟨⟨0,0,1⟩,v88,maskBits,(half4x0.extend v88 maskBits [138,186] (by decide +kernel)).lower⟩

def half4x2 : Region geometry :=
  let maskBits : ℕ := 0x400000100000040040000400430000000c0040000000000000000000000000000000000
  ⟨⟨0,0,1⟩,v126,maskBits,(half4x1.extend v126 maskBits [198,218,230,256,282] (by decide +kernel)).lower⟩

def half4x3 : Region geometry :=
  let maskBits : ℕ := 0x400000100000040040000400430000000c0042000020000000000000000000000000000
  ⟨⟨0,0,1⟩,v87,maskBits,(half4x2.extend v87 maskBits [113,133] (by decide +kernel)).lower⟩

def half4x4 : Region geometry :=
  let maskBits : ℕ := 0x400000100000040040000400430000000c0042000020008000000000000000000000000
  ⟨⟨0,0,1⟩,v64,maskBits,(half4x3.extend v64 maskBits [99] (by decide +kernel)).lower⟩

def half4x5 : Region geometry :=
  let maskBits : ℕ := 0x400000100000040040000400430000000c0042000020008000004000000000000000000
  ⟨⟨0,0,1⟩,v47,maskBits,(half4x4.extend v47 maskBits [74] (by decide +kernel)).lower⟩

def half4x6 : Region geometry :=
  let maskBits : ℕ := 0x400000100000040040000400430000000c0042000020008000004000000200000000000
  ⟨⟨0,0,1⟩,v29,maskBits,(half4x5.extend v29 maskBits [45] (by decide +kernel)).lower⟩

def half4x7 : Region geometry :=
  let maskBits : ℕ := 0x600000100000040040000400430000000c0042000020008000004000000200000000000
  ⟨⟨0,0,1⟩,v182,maskBits,(half4x6.extend v182 maskBits [281] (by decide +kernel)).lower⟩

def half4x8 : Region geometry :=
  let maskBits : ℕ := 0x600000180000040040000400430000000c0042000020008000004000000200000000000
  ⟨⟨0,0,1⟩,v164,maskBits,(half4x7.extend v164 maskBits [255] (by decide +kernel)).lower⟩

def half4x9 : Region geometry :=
  let maskBits : ℕ := 0x600000180000060040000600430000000c004600002001800000c000000600000000000
  ⟨⟨0,0,1⟩,v31,maskBits,(half4x8.extend v31 maskBits [46,75,100,134,197,229] (by decide +kernel)).lower⟩

def half4x10 : Region geometry :=
  let maskBits : ℕ := 0x600080180000060040000600430000000c004600002001800000c000000600000000000
  ⟨⟨0,0,1⟩,v173,maskBits,(half4x9.extend v173 maskBits [267] (by decide +kernel)).lower⟩

def half4x11 : Region geometry :=
  let maskBits : ℕ := 0x7000801c1000070040000700430000000c00c600002001800040c000000600000000000
  ⟨⟨0,0,1⟩,v90,maskBits,(half4x10.extend v90 maskBits [82,139,196,228,248,254,280] (by decide +kernel)).lower⟩

def half4x12 : Region geometry :=
  let maskBits : ℕ := 0x7000801c1000070040000700430000000c00c600003001800040c000000600000000000
  ⟨⟨0,0,1⟩,v72,maskBits,(half4x11.extend v72 maskBits [112] (by decide +kernel)).lower⟩

def half4x13 : Region geometry :=
  let maskBits : ℕ := 0x7000801c1000070050000700430000000c00c600003001800040c000000600000000000
  ⟨⟨0,0,1⟩,v138,maskBits,(half4x12.extend v138 maskBits [216] (by decide +kernel)).lower⟩

def half4x14 : Region geometry :=
  let maskBits : ℕ := 0x7002801c10800700d0000700c30000000e00c600003809800248c004000600100002000
  ⟨⟨0,0,1⟩,v175,maskBits,(half4x13.extend v175 maskBits [13,32,62,79,85,103,111,149,187,219,243,269] (by decide +kernel)).lower⟩

def half4x15 : Region geometry :=
  let maskBits : ℕ := 0x7003801c10c00708d0000700c30000000e00c600003909800648c005800600100002000
  ⟨⟨0,0,1⟩,v143,maskBits,(half4x14.extend v143 maskBits [59,60,86,108,223,242,268] (by decide +kernel)).lower⟩

def half4x16 : Region geometry :=
  let maskBits : ℕ := 0x7003801c10c00708d0000700c30000000e00c600003929800668c005808600100002000
  ⟨⟨0,0,1⟩,v68,maskBits,(half4x15.extend v68 maskBits [51,81,105] (by decide +kernel)).lower⟩

def half4x17 : Region geometry :=
  let maskBits : ℕ := 0x7203801e10c007aad0000781c30000000f01c60000397d80067ac00580f600100012000
  ⟨⟨0,0,1⟩,v180,maskBits,(half4x16.extend v180 maskBits [16,48,49,50,77,80,102,104,106,140,148,188,195,221,225,227,253,277] (by decide +kernel)).lower⟩

def half4x18 : Region geometry :=
  let maskBits : ℕ := 0x7203801e10c007aad0000781c30000000f01c60000397d80167ac00580f600500012004
  ⟨⟨0,0,1⟩,v3,maskBits,(half4x17.extend v3 maskBits [2,34,88] (by decide +kernel)).lower⟩

def half4x19 : Region geometry :=
  let maskBits : ℕ := 0x7203801e10c007aad0200781c30000000f01c60000397d80167ac00580f600500012004
  ⟨⟨0,0,1⟩,v134,maskBits,(half4x18.extend v134 maskBits [209] (by decide +kernel)).lower⟩

def half4x20 : Region geometry :=
  let maskBits : ℕ := 0x807203a01e10c807aad0280781c30000000f01c60080397d80367ac00580f600500012004
  ⟨⟨0,0,1⟩,v59,maskBits,(half4x19.extend v59 maskBits [89,123,207,239,265,291] (by decide +kernel)).lower⟩

def half4x21 : Region geometry :=
  let maskBits : ℕ := 0x807203a01e10c807aad0680781c30000000f01c60080397d80367ac00580f600520012004
  ⟨⟨0,0,1⟩,v135,maskBits,(half4x20.extend v135 maskBits [29,210] (by decide +kernel)).lower⟩

def half4x22 : Region geometry :=
  let maskBits : ℕ := 0xa07203a01e10c807aad0e80781c30000000f01c60080397d80367ac00580f600520012004
  ⟨⟨0,0,1⟩,v188,maskBits,(half4x21.extend v188 maskBits [211,289] (by decide +kernel)).lower⟩

def half4x23 : Region geometry :=
  let maskBits : ℕ := 0xa07203a81e10c807aad0e80781c30000000f01c60080397d80367ac00580f600520012004
  ⟨⟨0,0,1⟩,v170,maskBits,(half4x22.extend v170 maskBits [263] (by decide +kernel)).lower⟩

def half4x24 : Region geometry :=
  let maskBits : ℕ := 0xa07203a81e10ca07aad0e80781c30000000f01c60080397d80367ac00580f600520012004
  ⟨⟨0,0,1⟩,v153,maskBits,(half4x23.extend v153 maskBits [237] (by decide +kernel)).lower⟩

def half4x25 : Region geometry :=
  let maskBits : ℕ := 0xa07203a81e10ca07aad0e80781c30080000f01c60081397d80367ac00580f600520012004
  ⟨⟨0,0,1⟩,v110,maskBits,(half4x24.extend v110 maskBits [116,171] (by decide +kernel)).lower⟩

def half4x26 : Region geometry :=
  let maskBits : ℕ := 0xa17203a85e10ca17aad8e81781c30080000f01c60081397d80367ac00580f600520012404
  ⟨⟨0,0,1⟩,v137,maskBits,(half4x25.extend v137 maskBits [10,200,215,232,258,284] (by decide +kernel)).lower⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial
