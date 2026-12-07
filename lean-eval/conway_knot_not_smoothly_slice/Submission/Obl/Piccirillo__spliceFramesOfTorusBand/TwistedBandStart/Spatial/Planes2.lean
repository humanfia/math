-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedBandStart/Spatial/Planes2.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Spatial.Edges

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Spatial

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def half4x0 : Region geometry :=
  let maskBits : ℕ := 0x40000000000000000000000000000000000000000000000000000000000
  ⟨⟨0,0,1⟩,v129,maskBits,(region geometry ⟨0,0,1⟩ v129 maskBits [234] (by decide +kernel)).lower⟩

def half4x1 : Region geometry :=
  let maskBits : ℕ := 0x40000000000000008000000000000000000000000000000000000000000
  ⟨⟨0,0,1⟩,v96,maskBits,(half4x0.extend v96 maskBits [171] (by decide +kernel)).lower⟩

def half4x2 : Region geometry :=
  let maskBits : ℕ := 0x4000000000000000040000000000000008000000000000000000000000000000000000000000
  ⟨⟨0,0,1⟩,v168,maskBits,(half4x1.extend v168 maskBits [302] (by decide +kernel)).lower⟩

def half4x3 : Region geometry :=
  let maskBits : ℕ := 0x4000000000000000040000000000000008000000000000000070000000000000000000000000
  ⟨⟨0,0,1⟩,v55,maskBits,(half4x2.extend v55 maskBits [100,101,102] (by decide +kernel)).lower⟩

def half4x4 : Region geometry :=
  let maskBits : ℕ := 0x4000000000020000040000000000000008000000000000000070000000000000000000000000
  ⟨⟨0,0,1⟩,v142,maskBits,(half4x3.extend v142 maskBits [257] (by decide +kernel)).lower⟩

def half4x5 : Region geometry :=
  let maskBits : ℕ := 0x4000000000020000040000020000000008000008000000000070000000000000000000000000
  ⟨⟨0,0,1⟩,v113,maskBits,(half4x4.extend v113 maskBits [147,209] (by decide +kernel)).lower⟩

def half4x6 : Region geometry :=
  let maskBits : ℕ := 0x400000000000000000000000000004000000000020000040000020700000008000008000000000070000000000000000000000000
  ⟨⟨0,0,1⟩,v109,maskBits,(half4x5.extend v109 maskBits [200,201,202,418] (by decide +kernel)).lower⟩

def half4x7 : Region geometry :=
  let maskBits : ℕ := 0x400000000000200000080001000004000020000020000040000020700000008000008000200000070000200000200000000000000
  ⟨⟨0,0,1⟩,v202,maskBits,(half4x6.extend v202 maskBits [57,81,129,281,324,343,369] (by decide +kernel)).lower⟩

def half4x8 : Region geometry :=
  let maskBits : ℕ := 0x400000000000600000080001000004000020000020000040000020700000008000008000200000070000200000200000000000000
  ⟨⟨0,0,1⟩,v204,maskBits,(half4x7.extend v204 maskBits [370] (by decide +kernel)).lower⟩

def half4x9 : Region geometry :=
  let maskBits : ℕ := 0x400000000000600000080001000004000026000020000040000020f00000008000008000200000070000200000200000000000000
  ⟨⟨0,0,1⟩,v152,maskBits,(half4x8.extend v152 maskBits [203,277,278] (by decide +kernel)).lower⟩

def half4x10 : Region geometry :=
  let maskBits : ℕ := 0x400000000000600000080001000004000026000020000040000020f00000008000008000e00000070000200000200000000000000
  ⟨⟨0,0,1⟩,v73,maskBits,(half4x9.extend v73 maskBits [130,131] (by decide +kernel)).lower⟩

def half4x11 : Region geometry :=
  let maskBits : ℕ := 0x700000000000700000090001000004000026000020000040000020f00000008000008000e00000070000200010200000000000000
  ⟨⟨0,0,1⟩,v188,maskBits,(half4x10.extend v188 maskBits [64,340,368,416,417] (by decide +kernel)).lower⟩

def half4x12 : Region geometry :=
  let maskBits : ℕ := 0xf00000808000700000090001800004000066000020000040000020f00000008000008000e00000070000200010200000000000000
  ⟨⟨0,0,1⟩,v218,maskBits,(half4x11.extend v218 maskBits [282,323,387,395,419] (by decide +kernel)).lower⟩

def half4x13 : Region geometry :=
  let maskBits : ℕ := 0xf00000808000700000090001800004000066000020000050000020f00000018000008000e00000070000200010200000000000000
  ⟨⟨0,0,1⟩,v127,maskBits,(half4x12.extend v127 maskBits [172,232] (by decide +kernel)).lower⟩

def half4x14 : Region geometry :=
  let maskBits : ℕ := 0xf00000808000700000090001840004000066000060000070000020f00000018000008000e00000070000200010200000000000000
  ⟨⟨0,0,1⟩,v143,maskBits,(half4x13.extend v143 maskBits [233,258,318] (by decide +kernel)).lower⟩

def half4x15 : Region geometry :=
  let maskBits : ℕ := 0x8f000008c80007000010b0001840007000066000060000070000020f0000001800000c000e00000070000200010200000000000000
  ⟨⟨0,0,1⟩,v234,maskBits,(half4x14.extend v234 maskBits [146,300,301,341,348,390,391,423] (by decide +kernel)).lower⟩

def half4x16 : Region geometry :=
  let maskBits : ℕ := 0x8f000008c80007000010b00018400070000670000648000f0000021f0000001800040c001e04000070000600010200000000000000
  ⟨⟨0,0,1⟩,v138,maskBits,(half4x15.extend v138 maskBits [82,122,132,154,204,235,251,254,276] (by decide +kernel)).lower⟩

def half4x17 : Region geometry :=
  let maskBits : ℕ := 0x8f800008c80007000010b00018400070000670000648000f0000021f0000001800040c001e04000070000600010200000000000000
  ⟨⟨0,0,1⟩,v235,maskBits,(half4x16.extend v235 maskBits [415] (by decide +kernel)).lower⟩

def half4x18 : Region geometry :=
  let maskBits : ℕ := 0x8f800018c80007800030b00058601070000e70008648020f4000021f0000041e00048c001e06000070000700010200000000000000
  ⟨⟨0,0,1⟩,v181,maskBits,(half4x17.extend v181 maskBits [80,121,151,169,170,178,230,241,263,283,308,317,326,349,367,396] (by decide +kernel)).lower⟩

def half4x19 : Region geometry :=
  let maskBits : ℕ := 0x8f800018c80007800030b0005c603070000e70008648020f4000021f0000041e00048e001e06000070000700010200000000000000
  ⟨⟨0,0,1⟩,v170,maskBits,(half4x18.extend v170 maskBits [145,309,322] (by decide +kernel)).lower⟩

def half4x20 : Region geometry :=
  let maskBits : ℕ := 0x8f800018c80007800070b0005c603070000e70008648020f4000021f0000041e00048e001e06000078400700010200000000000000
  ⟨⟨0,0,1⟩,v194,maskBits,(half4x19.extend v194 maskBits [94,99,350] (by decide +kernel)).lower⟩

def half4x21 : Region geometry :=
  let maskBits : ℕ := 0x8f800018c80007800070b0005c603070000e70008648060f4000021f0000041e00048e001e06000078400700010200000000000000
  ⟨⟨0,0,1⟩,v132,maskBits,(half4x20.extend v132 maskBits [242] (by decide +kernel)).lower⟩

def half4x22 : Region geometry :=
  let maskBits : ℕ := 0x8f800018ce0007800070b8005c603070000e70008648060f4000021f0000041f00048e001e06000078400700010200000000000000
  ⟨⟨0,0,1⟩,v212,maskBits,(half4x21.extend v212 maskBits [168,339,385,386] (by decide +kernel)).lower⟩

def half4x23 : Region geometry :=
  let maskBits : ℕ := 0x8f800018ce0007800070b8005c603070000e700086480e0f4000021f0000041f00048e001e06000078400700010200000000000000
  ⟨⟨0,0,1⟩,v133,maskBits,(half4x22.extend v133 maskBits [243] (by decide +kernel)).lower⟩

def half4x24 : Region geometry :=
  let maskBits : ℕ := 0x8f80003cce0007800070b8005c603070000e700086480e0f4000021f0000041f00048e001e06000078400700010200000000000000
  ⟨⟨0,0,1⟩,v220,maskBits,(half4x23.extend v220 maskBits [394,397] (by decide +kernel)).lower⟩

def half4x25 : Region geometry :=
  let maskBits : ℕ := 0x8f80003cce0007800070b8005c603070000e700086480e0f4000021f0000041f00048e001e06020078400700010200000000000000
  ⟨⟨0,0,1⟩,v67,maskBits,(half4x24.extend v67 maskBits [113] (by decide +kernel)).lower⟩

def half4x26 : Region geometry :=
  let maskBits : ℕ := 0x8f80003cce0007800070b8005c603070000e700086480e0f4000021f0000041f00048e001f06020078400700010200000000000000
  ⟨⟨0,0,1⟩,v76,maskBits,(half4x25.extend v76 maskBits [128] (by decide +kernel)).lower⟩

def half4x27 : Region geometry :=
  let maskBits : ℕ := 0x8f80003cce0007800070b8005c607070000e700086480e0f4000021f0000041f00048e001f06020078400700010200000000000000
  ⟨⟨0,0,1⟩,v171,maskBits,(half4x26.extend v171 maskBits [310] (by decide +kernel)).lower⟩

def half4x28 : Region geometry :=
  let maskBits : ℕ := 0x8f80003cce00078000f0b8005c607070000e700186480e0f4000021f0000041f00048f001f06020078400700010200000000000100
  ⟨⟨0,0,1⟩,v195,maskBits,(half4x27.extend v195 maskBits [8,144,264,351] (by decide +kernel)).lower⟩

def half4x29 : Region geometry :=
  let maskBits : ℕ := 0x8f80003cce00078000f0b8005c607070001e700186480e0f4000021f0000041f00048f001f07020078400700010200000000020100
  ⟨⟨0,0,1⟩,v16,maskBits,(half4x28.extend v16 maskBits [17,120,284] (by decide +kernel)).lower⟩

def half4x30 : Region geometry :=
  let maskBits : ℕ := 0x88f80803cce00078080f0b8025c607070001e704186480e0f4000021f0000041f00048f001f0702007c400700010200000040020100
  ⟨⟨0,0,1⟩,v183,maskBits,(half4x29.extend v183 maskBits [30,98,270,329,359,407,427] (by decide +kernel)).lower⟩

def half4x31 : Region geometry :=
  let maskBits : ℕ := 0x88f80807cce000780c0f0b8025c607070001e704186480e0f4000021f0000041f00048f001f0702007c400700010200040040020100
  ⟨⟨0,0,1⟩,v221,maskBits,(half4x30.extend v221 maskBits [42,358,398] (by decide +kernel)).lower⟩

def half4x32 : Region geometry :=
  let maskBits : ℕ := 0x10488f80807cce000780c2f0b8025c607070001e704186480e0f4000021f0000041f00048f001f0702007c400700010200040040020100
  ⟨⟨0,0,1⟩,v239,maskBits,(half4x31.extend v239 maskBits [353,430,436] (by decide +kernel)).lower⟩

def half5x0 : Region geometry :=
  let maskBits : ℕ := 0x900000000000000000000000000000000000000000000000000000000
  ⟨⟨0,0,-1⟩,v123,maskBits,(region geometry ⟨0,0,-1⟩ v123 maskBits [224,227] (by decide +kernel)).lower⟩

def half5x1 : Region geometry :=
  let maskBits : ℕ := 0x20000000000000000980000000000000000000000000000000000000000000000000000000
  ⟨⟨0,0,-1⟩,v160,maskBits,(half5x0.extend v160 maskBits [223,293] (by decide +kernel)).lower⟩

def half5x2 : Region geometry :=
  let maskBits : ℕ := 0x20000000000000001980000000000000000000000000000000000000000000000000000000
  ⟨⟨0,0,-1⟩,v124,maskBits,(half5x1.extend v124 maskBits [228] (by decide +kernel)).lower⟩

def half5x3 : Region geometry :=
  let maskBits : ℕ := 0x20000000000020001980000002000000000000000000000000000000000000000000000000
  ⟨⟨0,0,-1⟩,v135,maskBits,(half5x2.extend v135 maskBits [193,245] (by decide +kernel)).lower⟩

def half5x4 : Region geometry :=
  let maskBits : ℕ := 0x60000000000020001980000002000000000000000000000000000000000000000000000000
  ⟨⟨0,0,-1⟩,v162,maskBits,(half5x3.extend v162 maskBits [294] (by decide +kernel)).lower⟩

def half5x5 : Region geometry :=
  let maskBits : ℕ := 0x1000060000000000020001f80000002007000000000000000000000000000000000000000000000
  ⟨⟨0,0,-1⟩,v173,maskBits,(half5x4.extend v173 maskBits [180,181,182,225,226,312] (by decide +kernel)).lower⟩

def half5x6 : Region geometry :=
  let maskBits : ℕ := 0x1000060000004000020001f80000002007000000000080000000000010000000000000000000000
  ⟨⟨0,0,-1⟩,v146,maskBits,(half5x5.extend v146 maskBits [88,139,266] (by decide +kernel)).lower⟩

def half5x7 : Region geometry :=
  let maskBits : ℕ := 0x1000060000004000020001f8000000a007000000000080000000000010000000000000000000000
  ⟨⟨0,0,-1⟩,v105,maskBits,(half5x6.extend v105 maskBits [195] (by decide +kernel)).lower⟩

def half5x8 : Region geometry :=
  let maskBits : ℕ := 0x200001000070000004000060001f8000000a00700000c000080000380000010000000000000000000000
  ⟨⟨0,0,-1⟩,v185,maskBits,(half5x7.extend v185 maskBits [115,116,117,158,159,246,292,333] (by decide +kernel)).lower⟩

def half5x9 : Region geometry :=
  let maskBits : ℕ := 0x40000000000200001000070000004000060001f8000000a00700000c000080000380000010000100000000000000000
  ⟨⟨0,0,-1⟩,v38,maskBits,(half5x8.extend v38 maskBits [68,378] (by decide +kernel)).lower⟩

def half5x10 : Region geometry :=
  let maskBits : ℕ := 0x4000000000020000300007000000c000060001f8020001a00700000c0000c0000380000018000300000000000000000
  ⟨⟨0,0,-1⟩,v40,maskBits,(half5x9.extend v40 maskBits [69,87,138,196,213,267,313] (by decide +kernel)).lower⟩

def half5x11 : Region geometry :=
  let maskBits : ℕ := 0x86000000000024000300007000000c000060001f8020001a00700000c0000c0000380000018000700000000000000000
  ⟨⟨0,0,-1⟩,v208,maskBits,(half5x10.extend v208 maskBits [70,330,377,383] (by decide +kernel)).lower⟩

def half5x12 : Region geometry :=
  let maskBits : ℕ := 0x86000000000024000300007000000c000060001f8020001a00700000c0000c0000380000018000700000000040000000
  ⟨⟨0,0,-1⟩,v24,maskBits,(half5x11.extend v24 maskBits [30] (by decide +kernel)).lower⟩

def half5x13 : Region geometry :=
  let maskBits : ℕ := 0x40000000000086400000000024000300007000000c000060001f8020001a00700000c0000c0000380000018000700000080040000000
  ⟨⟨0,0,-1⟩,v207,maskBits,(half5x12.extend v207 maskBits [43,374,430] (by decide +kernel)).lower⟩

def half5x14 : Region geometry :=
  let maskBits : ℕ := 0x40000000000086404000000064000300007000000c000060001f8020001a00700000c0000c0000380000018000700000080040000000
  ⟨⟨0,0,-1⟩,v186,maskBits,(half5x13.extend v186 maskBits [334,366] (by decide +kernel)).lower⟩

def half5x15 : Region geometry :=
  let maskBits : ℕ := 0x40000020000086404000000064000300007000000c000060001f8020001a00700000c0000c0000380000018000700000080040000000
  ⟨⟨0,0,-1⟩,v225,maskBits,(half5x14.extend v225 maskBits [405] (by decide +kernel)).lower⟩

def half5x16 : Region geometry :=
  let maskBits : ℕ := 0x40000020000086404000000064000300007000002c000060001f8030001a00700000c0000c0000380000018000700000080040000000
  ⟨⟨0,0,-1⟩,v149,maskBits,(half5x15.extend v149 maskBits [212,269] (by decide +kernel)).lower⟩

def half5x17 : Region geometry :=
  let maskBits : ℕ := 0x40000020000086404000000066000300007000002c000060001f8030001a00700000c0000e0000380000018000700000080040000000
  ⟨⟨0,0,-1⟩,v182,maskBits,(half5x16.extend v182 maskBits [137,329] (by decide +kernel)).lower⟩

def half5x18 : Region geometry :=
  let maskBits : ℕ := 0x48000020000086404002000066000300007000002c000060001f8030001a00700000c0000e0000380000018000700008080040000000
  ⟨⟨0,0,-1⟩,v236,maskBits,(half5x17.extend v236 maskBits [51,353,427] (by decide +kernel)).lower⟩

def half5x19 : Region geometry :=
  let maskBits : ℕ := 0x1048000020000086404002000066000300007000002c000060001f8030001a00700000c0000e0000380000018000700008080040000000
  ⟨⟨0,0,-1⟩,v3,maskBits,(half5x18.extend v3 maskBits [436] (by decide +kernel)).lower⟩

def half5x20 : Region geometry :=
  let maskBits : ℕ := 0x10480000a0000086604002000066000300007000002c000060001f8030001a00700000c0000e0000380000018000700008080040000000
  ⟨⟨0,0,-1⟩,v206,maskBits,(half5x19.extend v206 maskBits [373,407] (by decide +kernel)).lower⟩

def half5x21 : Region geometry :=
  let maskBits : ℕ := 0x10480000a000008660400200006600030000f000002c000060001f8030001a00700002c0000e00003c0000018000700008080040000000
  ⟨⟨0,0,-1⟩,v93,maskBits,(half5x20.extend v93 maskBits [114,161,295] (by decide +kernel)).lower⟩

def half5x22 : Region geometry :=
  let maskBits : ℕ := 0x10480000a0400086e0400280006e00030000f000002c000060001f8030001a00700002c0000e00003c0000018000700008080040000000
  ⟨⟨0,0,-1⟩,v194,maskBits,(half5x21.extend v194 maskBits [331,351,375,398] (by decide +kernel)).lower⟩

def half5x23 : Region geometry :=
  let maskBits : ℕ := 0x10480002a0400086e0400280006e00030000f000003c000060001f8030001a00700002c0000e80003c0000058000700008080040000000
  ⟨⟨0,0,-1⟩,v53,maskBits,(half5x22.extend v53 maskBits [90,135,268,409] (by decide +kernel)).lower⟩

def half5x24 : Region geometry :=
  let maskBits : ℕ := 0x10480002a0400086e0400280006e80034000f000003c000068001f8030003a0070001ac0000e80003c0000058000700008080040000000
  ⟨⟨0,0,-1⟩,v94,maskBits,(half5x23.extend v94 maskBits [163,164,197,243,310,327] (by decide +kernel)).lower⟩

def half5x25 : Region geometry :=
  let maskBits : ℕ := 0x104a0002a0400086e0400280006e80034001f000003c000068001f8030003a0070001ac0000e80003e0000058000700008080040000000
  ⟨⟨0,0,-1⟩,v235,maskBits,(half5x24.extend v235 maskBits [113,296,425] (by decide +kernel)).lower⟩

def half5x26 : Region geometry :=
  let maskBits : ℕ := 0x104a0006a0400086e0400280006e80034001f000003c000468001f8030007a0070001ac0000e80003e0000058100700008080040000000
  ⟨⟨0,0,-1⟩,v138,maskBits,(half5x25.extend v138 maskBits [80,198,250,410] (by decide +kernel)).lower⟩

def half5x27 : Region geometry :=
  let maskBits : ℕ := 0x104a0006a0400086f0400280006ec0034001f800003c00046e001f803c007e0070021ae0000e80003e0000058102700008080040000000
  ⟨⟨0,0,-1⟩,v130,maskBits,(half5x26.extend v130 maskBits [73,157,169,194,210,211,241,242,291,326,372] (by decide +kernel)).lower⟩

def half5x28 : Region geometry :=
  let maskBits : ℕ := 0x104b0006a0400086f0400280006ec0234001f80008fc00046e001f803c007e0070021ae0000e80003e0000058102700008080040000000
  ⟨⟨0,0,-1⟩,v176,maskBits,(half5x27.extend v176 maskBits [270,271,275,317,424] (by decide +kernel)).lower⟩

def half5x29 : Region geometry :=
  let maskBits : ℕ := 0x104b0006a0400086f0400280006ec0234001f80008fc00846e001f803c007e0070031ae0000e81013e0000058102700008080040000000
  ⟨⟨0,0,-1⟩,v140,maskBits,(half5x28.extend v140 maskBits [120,128,168,255] (by decide +kernel)).lower⟩

def half5x30 : Region geometry :=
  let maskBits : ℕ := 0x104b8006a0400086f0400280006ec0234001f80008fc00846e001f803c007e0070031ae0000e81013e0000058102700008080040000000
  ⟨⟨0,0,-1⟩,v233,maskBits,(half5x29.extend v233 maskBits [423] (by decide +kernel)).lower⟩

def half5x31 : Region geometry :=
  let maskBits : ℕ := 0x104b8006a0400486f0400280086ec0234011f80008fc008c6e001f803c007e0070031ae4000e81013e0000058102700008080040020100
  ⟨⟨0,0,-1⟩,v188,maskBits,(half5x30.extend v188 maskBits [8,17,154,251,300,339,386] (by decide +kernel)).lower⟩

def half5x32 : Region geometry :=
  let maskBits : ℕ := 0x104b8086a0400486f0400280086ec0234011f80008fc008c6e001f803c007e0070031ae4000e81013e0000058102700008080040020100
  ⟨⟨0,0,-1⟩,v229,maskBits,(half5x31.extend v229 maskBits [415] (by decide +kernel)).lower⟩

def half6x0 : Region geometry :=
  let maskBits : ℕ := 0x4000000000000400000000000000000000000000000000000000000000
  ⟨⟨1,1,1⟩,v100,maskBits,(region geometry ⟨1,1,1⟩ v100 maskBits [178,230] (by decide +kernel)).lower⟩

def half6x1 : Region geometry :=
  let maskBits : ℕ := 0x20000000000000000000004000000000000400000000000000000000001000000000000000000000
  ⟨⟨1,1,1⟩,v48,maskBits,(half6x0.extend v48 maskBits [84,317] (by decide +kernel)).lower⟩

def half6x2 : Region geometry :=
  let maskBits : ℕ := 0x180000000000020000000000000000000004000000000000400000000000000000000001000000000000000000000
  ⟨⟨1,1,1⟩,v202,maskBits,(half6x1.extend v202 maskBits [367,368] (by decide +kernel)).lower⟩

def half6x3 : Region geometry :=
  let maskBits : ℕ := 0x180000000000060000000000040000000004000000000000400000000000000000000001000000000000000000000
  ⟨⟨1,1,1⟩,v177,maskBits,(half6x2.extend v177 maskBits [270,318] (by decide +kernel)).lower⟩

def half6x4 : Region geometry :=
  let maskBits : ℕ := 0x380000000000060000000000840000000004000000000000400000000000000000000001000000000000000000000
  ⟨⟨1,1,1⟩,v203,maskBits,(half6x3.extend v203 maskBits [275,369] (by decide +kernel)).lower⟩

def half6x5 : Region geometry :=
  let maskBits : ℕ := 0x380400000000060000000000840000000004000000000000400000000000000000000001000000000000000000000
  ⟨⟨1,1,1⟩,v198,maskBits,(half6x4.extend v198 maskBits [358] (by decide +kernel)).lower⟩

def half6x6 : Region geometry :=
  let maskBits : ℕ := 0x300000000380400000000060000000000840000000014000000000000410000000000000000000001000000000040000000000
  ⟨⟨1,1,1⟩,v128,maskBits,(half6x5.extend v128 maskBits [42,172,232,404,405] (by decide +kernel)).lower⟩

def half6x7 : Region geometry :=
  let maskBits : ℕ := 0x10400000304000000380400000000060000000000840000000014000000000000410000000000000000000001000000000040000000000
  ⟨⟨1,1,1⟩,v239,maskBits,(half6x6.extend v239 maskBits [398,430,436] (by decide +kernel)).lower⟩

def half6x8 : Region geometry :=
  let maskBits : ℕ := 0x10400000304000000380460000000060000000000840000000014000000000000410000000000000000000001000000000040000000000
  ⟨⟨1,1,1⟩,v197,maskBits,(half6x7.extend v197 maskBits [353,354] (by decide +kernel)).lower⟩

def half6x9 : Region geometry :=
  let maskBits : ℕ := 0x104000003c40000003804600000000600000000008400000000140000000000004100000000000000000000010000000000c0000000000
  ⟨⟨1,1,1⟩,v26,maskBits,(half6x8.extend v26 maskBits [43,402,403] (by decide +kernel)).lower⟩

def half6x10 : Region geometry :=
  let maskBits : ℕ := 0x114000003c40000003806600000000600000000008418000000140000000000004100000030000000000000010000000000c0000000000
  ⟨⟨1,1,1⟩,v145,maskBits,(half6x9.extend v145 maskBits [144,145,263,264,357,432] (by decide +kernel)).lower⟩

def half6x11 : Region geometry :=
  let maskBits : ℕ := 0x114000003c40000003806600000000600000000008418000000140000000000004100000030000000000000450000000000c0000000000
  ⟨⟨1,1,1⟩,v50,maskBits,(half6x10.extend v50 maskBits [86,90] (by decide +kernel)).lower⟩

def half6x12 : Region geometry :=
  let maskBits : ℕ := 0x114000003c40000003806600000000620000000008418000000140000000000004100000030000000000000450000000000c0000000000
  ⟨⟨1,1,1⟩,v173,maskBits,(half6x11.extend v173 maskBits [313] (by decide +kernel)).lower⟩

def half6x13 : Region geometry :=
  let maskBits : ℕ := 0x114000003c4000000380e60000000073e000000008538000000140000000000004100000030200000000000450000000000c0000000000
  ⟨⟨1,1,1⟩,v169,maskBits,(half6x12.extend v169 maskBits [137,265,268,309,310,311,312,316,359] (by decide +kernel)).lower⟩

def half6x14 : Region geometry :=
  let maskBits : ℕ := 0x114000003c4000000380e60000000073e00000000853c000000140000000000004100000038200000000000450000000000c0000000000
  ⟨⟨1,1,1⟩,v83,maskBits,(half6x13.extend v83 maskBits [143,262] (by decide +kernel)).lower⟩

def half6x15 : Region geometry :=
  let maskBits : ℕ := 0x114000003c4000000380e60000000073e00000000853c000000140000000000004100000038200000000080450000000000c0000000000
  ⟨⟨1,1,1⟩,v55,maskBits,(half6x14.extend v55 maskBits [99] (by decide +kernel)).lower⟩

def half6x16 : Region geometry :=
  let maskBits : ℕ := 0x114000003c4000000380e60000000073e80000000853c000000140000000000004100000038200000000080450000000000c0000000000
  ⟨⟨1,1,1⟩,v167,maskBits,(half6x15.extend v167 maskBits [307] (by decide +kernel)).lower⟩

def half6x17 : Region geometry :=
  let maskBits : ℕ := 0x114000003c4000000380e60000000073e80000000853c000000140000000800004100000038201000000080450000000000c0000000000
  ⟨⟨1,1,1⟩,v69,maskBits,(half6x16.extend v69 maskBits [128,199] (by decide +kernel)).lower⟩

def half6x18 : Region geometry :=
  let maskBits : ℕ := 0x114098403c4000000380e60000000073e80000100c53c000000140000000800004110000038201010000080450000000000c0000000000
  ⟨⟨1,1,1⟩,v158,maskBits,(half6x17.extend v158 maskBits [120,168,274,284,414,419,420,423] (by decide +kernel)).lower⟩

def half6x19 : Region geometry :=
  let maskBits : ℕ := 0x114098c03c4000002380e60000008073e800003c0c53c0000c0140000010800004111800038201078000080450040000000c0000000000
  ⟨⟨1,1,1⟩,v207,maskBits,(half6x18.extend v207 maskBits [74,119,121,122,163,164,204,242,243,282,283,285,327,373,415] (by decide +kernel)).lower⟩

def half6x20 : Region geometry :=
  let maskBits : ℕ := 0x114098c03c4000002380e60000008073e800003c0c53c0000c0140000010800004111800038201078000080450040000000c0000020100
  ⟨⟨1,1,1⟩,v9,maskBits,(half6x19.extend v9 maskBits [8,17] (by decide +kernel)).lower⟩

def half6x21 : Region geometry :=
  let maskBits : ℕ := 0x114098c03c4000002380e60004008073e800003c0c53c0000c0140000010800004111800038201078000080450040400000c0000020100
  ⟨⟨1,1,1⟩,v186,maskBits,(half6x20.extend v186 maskBits [66,338] (by decide +kernel)).lower⟩

def half6x22 : Region geometry :=
  let maskBits : ℕ := 0x114098c03c4006002380e6000e488073e800003c0c53c0000c0140000010800004111800038201078000080450042440000c0000020100
  ⟨⟨1,1,1⟩,v185,maskBits,(half6x21.extend v185 maskBits [62,69,331,334,337,339,385,386] (by decide +kernel)).lower⟩

def half6x23 : Region geometry :=
  let maskBits : ℕ := 0x114098c03c4007802380e6000e488073e800003c0c53c0000c0140000010800004111800038201078200080450042440000c0000020100
  ⟨⟨1,1,1⟩,v210,maskBits,(half6x22.extend v210 maskBits [113,383,384] (by decide +kernel)).lower⟩

def half6x24 : Region geometry :=
  let maskBits : ℕ := 0x114098c03c4007802380e6000e488073e800003c0c53c0000c0140000010800004111800838201078200080450042440000c0000020100
  ⟨⟨1,1,1⟩,v88,maskBits,(half6x23.extend v88 maskBits [151] (by decide +kernel)).lower⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Spatial
