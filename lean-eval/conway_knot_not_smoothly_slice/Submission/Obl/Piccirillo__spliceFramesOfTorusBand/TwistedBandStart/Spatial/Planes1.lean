-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedBandStart/Spatial/Planes1.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Spatial.Edges

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Spatial

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def half2x0 : Region geometry :=
  let maskBits : ℕ := 0x260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  ⟨⟨0,1,0⟩,v198,maskBits,(region geometry ⟨0,1,0⟩ v198 maskBits [353,354,357] (by decide +kernel)).lower⟩

def half2x1 : Region geometry :=
  let maskBits : ℕ := 0x260000000000000000000000000000000400000008006000000000000000000000000000000000000000000000
  ⟨⟨0,1,0⟩,v102,maskBits,(half2x0.extend v102 maskBits [181,182,195,226] (by decide +kernel)).lower⟩

def half2x2 : Region geometry :=
  let maskBits : ℕ := 0x260000000000000000000000000000001400000008007000000000000000000000000000000000100000000000
  ⟨⟨0,1,0⟩,v124,maskBits,(half2x1.extend v124 maskBits [44,180,228] (by decide +kernel)).lower⟩

def half2x3 : Region geometry :=
  let maskBits : ℕ := 0x11400000000000000000260000000000000000000000000000001e00000008007000000000000000000000000000000000100000000000
  ⟨⟨0,1,0⟩,v239,maskBits,(half2x2.extend v239 maskBits [225,227,430,432,436] (by decide +kernel)).lower⟩

def half2x4 : Region geometry :=
  let maskBits : ℕ := 0x11400000004000000000260000000000000000000000000000001e00000008007000000000000000000000000000000000100000000000
  ⟨⟨0,1,0⟩,v221,maskBits,(half2x3.extend v221 maskBits [398] (by decide +kernel)).lower⟩

def half2x5 : Region geometry :=
  let maskBits : ℕ := 0x114000001c4000000000260000000001e00000000000000000001e00000008007000000000000000000000040000000000100000000000
  ⟨⟨0,1,0⟩,v169,maskBits,(half2x4.extend v169 maskBits [90,309,310,311,312,402,403,404] (by decide +kernel)).lower⟩

def half2x6 : Region geometry :=
  let maskBits : ℕ := 0x114000001c6000000000260000000001e00000000000000000001e00000008007000000000000000000000040000000000100000000000
  ⟨⟨0,1,0⟩,v219,maskBits,(half2x5.extend v219 maskBits [397] (by decide +kernel)).lower⟩

def half2x7 : Region geometry :=
  let maskBits : ℕ := 0x114000001c6000000000260000000001e00000000007840000001f80000008007000000007180000000000750000000008300000000000
  ⟨⟨0,1,0⟩,v147,maskBits,(half2x6.extend v147 maskBits [45,51,88,92,93,94,139,140,144,145,146,223,224,258,263,264,265,266] (by decide +kernel)).lower⟩

def half2x8 : Region geometry :=
  let maskBits : ℕ := 0x114000001c60000000002e0000000001e00000000007c40000001f80000008007000000007980000000000750000000008380000000000
  ⟨⟨0,1,0⟩,v24,maskBits,(half2x7.extend v24 maskBits [43,143,262,355] (by decide +kernel)).lower⟩

def half2x9 : Region geometry :=
  let maskBits : ℕ := 0x114000001c70000000002e0000000001e00000000007c40000001f80000008007000000007980000000000750000000008380000000000
  ⟨⟨0,1,0⟩,v218,maskBits,(half2x8.extend v218 maskBits [396] (by decide +kernel)).lower⟩

def half2x10 : Region geometry :=
  let maskBits : ℕ := 0x114000001c70000000002e0000000001f00000000007c40000001f80000008007000000007980000000000750000000008380000000000
  ⟨⟨0,1,0⟩,v168,maskBits,(half2x9.extend v168 maskBits [308] (by decide +kernel)).lower⟩

def half2x11 : Region geometry :=
  let maskBits : ℕ := 0x114800001c70000000006e8000000003f00000000007c40000001f800000180070000000079800000000007580000000183c0000000000
  ⟨⟨0,1,0⟩,v174,maskBits,(half2x10.extend v174 maskBits [42,52,87,196,313,351,358,427] (by decide +kernel)).lower⟩

def half2x12 : Region geometry :=
  let maskBits : ℕ := 0x114800001c70000000006e8000000003f80000000007c40000001f800000180070000000079800000000007d80000000183c0000000000
  ⟨⟨0,1,0⟩,v58,maskBits,(half2x11.extend v58 maskBits [91,307] (by decide +kernel)).lower⟩

def half2x13 : Region geometry :=
  let maskBits : ℕ := 0x114a00001c70000000006e8000000003f80000000007c40000001f800000180070000000079800000000007d80000000183c0000000000
  ⟨⟨0,1,0⟩,v235,maskBits,(half2x12.extend v235 maskBits [425] (by decide +kernel)).lower⟩

def half2x14 : Region geometry :=
  let maskBits : ℕ := 0x114b00001c7400000000ee8000000003f8000000000fc40000003f800000180078000000079c00000000007d80000000183c0000000000
  ⟨⟨0,1,0⟩,v125,maskBits,(half2x13.extend v125 maskBits [138,179,229,267,359,394,424] (by decide +kernel)).lower⟩

def half2x15 : Region geometry :=
  let maskBits : ℕ := 0x114b00001c7c80000000eef080000013f8600000000fc78000003f8000007800780000030f9c00000000f87de0000000183e0000000000
  ⟨⟨0,1,0⟩,v190,maskBits,(half2x14.extend v190 maskBits [41,85,86,99,100,101,102,103,147,152,153,197,198,255,256,257,301,302,316,343,348,349,350,391,395] (by decide +kernel)).lower⟩

def half2x16 : Region geometry :=
  let maskBits : ℕ := 0x114b00001c7cc0000000eef080000013f8600000000fc78000003f8000007800780000030f9c00000000fc7de00000001c3e0000000000
  ⟨⟨0,1,0⟩,v215,maskBits,(half2x15.extend v215 maskBits [50,98,390] (by decide +kernel)).lower⟩

def half2x17 : Region geometry :=
  let maskBits : ℕ := 0x114b00001c7cc0000000eef0a0000013f8700000000fc78000007f80000078007c0000030f9c00000000fc7de00000001c3e0000000000
  ⟨⟨0,1,0⟩,v189,maskBits,(half2x16.extend v189 maskBits [178,230,300,341] (by decide +kernel)).lower⟩

def half2x18 : Region geometry :=
  let maskBits : ℕ := 0x114b00001c7cc0000000eef0a0000013f8720000000fc78000007f80000078007c0000030f9c00000004fc7de00000077c3e0000000000
  ⟨⟨0,1,0⟩,v164,maskBits,(half2x17.extend v164 maskBits [53,54,56,57,58,106,297] (by decide +kernel)).lower⟩

def half2x19 : Region geometry :=
  let maskBits : ℕ := 0x114b00001e7cc0000000eef0e0000013f87a0000000fc78000007f80000078007c0000030f9c00000006fc7de00000077c3e0000000000
  ⟨⟨0,1,0⟩,v61,maskBits,(half2x18.extend v61 maskBits [105,299,342,401] (by decide +kernel)).lower⟩

def half2x20 : Region geometry :=
  let maskBits : ℕ := 0x114b80003e7cc8000080eef0f0000013f87b0000002fc78800007f802000f8007c0000030f9c80000006fc7de00000077c3f0000000100
  ⟨⟨0,1,0⟩,v233,maskBits,(half2x19.extend v233 maskBits [8,40,135,199,213,251,269,296,340,367,387,405,423] (by decide +kernel)).lower⟩

def half2x21 : Region geometry :=
  let maskBits : ℕ := 0x114b80003e7cc8000180eef0f000003bf87b0000003fc7c800007f802000fc007e0000038f9e80000006fc7de00000077c3f0000000100
  ⟨⟨0,1,0⟩,v202,maskBits,(half2x20.extend v202 maskBits [137,151,177,194,254,268,315,317,368] (by decide +kernel)).lower⟩

def half2x22 : Region geometry :=
  let maskBits : ℕ := 0x114b80003e7cc8000180eef0f000007bf87b0000003fc7c800007f802000fc007e0000038f9e80000006fc7de00000077c3f0000000100
  ⟨⟨0,1,0⟩,v177,maskBits,(half2x21.extend v177 maskBits [318] (by decide +kernel)).lower⟩

def half2x23 : Region geometry :=
  let maskBits : ℕ := 0x114b80003e7cc8000180eef0f000087bf87b0000003fc7c800057f802000fc007e1800038f9e80000006fc7de00000077c3f0000000100
  ⟨⟨0,1,0⟩,v129,maskBits,(half2x22.extend v129 maskBits [171,172,232,234,323] (by decide +kernel)).lower⟩

def half2x24 : Region geometry :=
  let maskBits : ℕ := 0x114b80003e7cc8000580eef0f000187bf87b8000003fc7c800057f802000fc007e1800038f9e80000006fc7de00000077c3f0000000100
  ⟨⟨0,1,0⟩,v162,maskBits,(half2x23.extend v162 maskBits [295,324,370] (by decide +kernel)).lower⟩

def half2x25 : Region geometry :=
  let maskBits : ℕ := 0x114b80043e7cc8001d80eef0f000187bf87b8000703fc7c800057f802000fc007e1800038f9e80000006fc7de00000077c3f0000000100
  ⟨⟨0,1,0⟩,v206,maskBits,(half2x24.extend v206 maskBits [276,277,278,371,372,410] (by decide +kernel)).lower⟩

def half2x26 : Region geometry :=
  let maskBits : ℕ := 0x114b80043e7cc8001d80eef0f000387bf87b8000703fc7c800057f802000fc007e1800038f9e80000006fc7de00000077c3f0000000100
  ⟨⟨0,1,0⟩,v180,maskBits,(half2x25.extend v180 maskBits [325] (by decide +kernel)).lower⟩

def half2x27 : Region geometry :=
  let maskBits : ℕ := 0x114b88043e7cc8001d80eef0f000387bf87b8800703fc7c800057f802000fc007e1800038f9e80000206fc7de00000077c3f0000000100
  ⟨⟨0,1,0⟩,v232,maskBits,(half2x26.extend v232 maskBits [113,291,419] (by decide +kernel)).lower⟩

def half2x28 : Region geometry :=
  let maskBits : ℕ := 0x114b88043e7cc8001d80eef0f000387bf87b8860703fc7c800057f802000fc007e1800038f9e80000206fc7de00000077c3f0000000100
  ⟨⟨0,1,0⟩,v157,maskBits,(half2x27.extend v157 maskBits [285,286] (by decide +kernel)).lower⟩

def half2x29 : Region geometry :=
  let maskBits : ℕ := 0x114b8c043e7cc8001d80eef0f000387bf87b8860703fc7c810057f802004fc007e1806038f9e8000c206fc7de00000077c3f0000000100
  ⟨⟨0,1,0⟩,v231,maskBits,(half2x28.extend v231 maskBits [118,119,161,162,202,244,418] (by decide +kernel)).lower⟩

def half2x30 : Region geometry :=
  let maskBits : ℕ := 0x114b8e043e7cc8001d80eef0f000387bf87b8868703fc7c818057f802004fc007e180e038f9e8002c206fc7de00000077c3f0000000100
  ⟨⟨0,1,0⟩,v156,maskBits,(half2x29.extend v156 maskBits [121,163,243,283,417] (by decide +kernel)).lower⟩

def half2x31 : Region geometry :=
  let maskBits : ℕ := 0x114b8e043e7cc8001d80eef0f009387bf87b8878743fc7c818057f802004fc007e190e038f9e8103c206fc7de00220077c3f0000000100
  ⟨⟨0,1,0⟩,v40,maskBits,(half2x30.extend v40 maskBits [69,73,120,128,168,274,284,328,331] (by decide +kernel)).lower⟩

def half3x0 : Region geometry :=
  let maskBits : ℕ := 0x2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  ⟨⟨0,-1,0⟩,v208,maskBits,(region geometry ⟨0,-1,0⟩ v208 maskBits [374,375,377] (by decide +kernel)).lower⟩

def half3x1 : Region geometry :=
  let maskBits : ℕ := 0x6c000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000
  ⟨⟨0,-1,0⟩,v183,maskBits,(half3x0.extend v183 maskBits [329,330,378] (by decide +kernel)).lower⟩

def half3x2 : Region geometry :=
  let maskBits : ℕ := 0x10000000006c0000000002e0000000000000000000000000000000000000000000000000000000000000000200000000000000000
  ⟨⟨0,-1,0⟩,v185,maskBits,(half3x1.extend v185 maskBits [69,331,333,416] (by decide +kernel)).lower⟩

def half3x3 : Region geometry :=
  let maskBits : ℕ := 0x30000000006c0000000002e0000000000000000000000000000000800000000000000000000000000000000200000000000000000
  ⟨⟨0,-1,0⟩,v231,maskBits,(half3x2.extend v231 maskBits [203,417] (by decide +kernel)).lower⟩

def half3x4 : Region geometry :=
  let maskBits : ℕ := 0x30000000006c0000000002e0000000000040000000008000000000800000000000000000000000000000000200000000000000000
  ⟨⟨0,-1,0⟩,v155,maskBits,(half3x3.extend v155 maskBits [243,282] (by decide +kernel)).lower⟩

def half3x5 : Region geometry :=
  let maskBits : ℕ := 0x30000000006c0000000002e0000000000040000000008000000000800000000020000000000000000000000200000000000000000
  ⟨⟨0,-1,0⟩,v90,maskBits,(half3x4.extend v90 maskBits [161] (by decide +kernel)).lower⟩

def half3x6 : Region geometry :=
  let maskBits : ℕ := 0x70000000086c0000000002e0000000000040000000038000000000c00000000068000000000000000000000200000000000000000
  ⟨⟨0,-1,0⟩,v232,maskBits,(half3x5.extend v232 maskBits [159,162,202,244,245,383,418] (by decide +kernel)).lower⟩

def half3x7 : Region geometry :=
  let maskBits : ℕ := 0x70000000086c0000000002e00000000106c000000003e000000001c00000000068000000005000000000000200000000000000000
  ⟨⟨0,-1,0⟩,v160,maskBits,(half3x6.extend v160 maskBits [120,122,204,241,242,283,285,286,292] (by decide +kernel)).lower⟩

def half3x8 : Region geometry :=
  let maskBits : ℕ := 0x70000000086c0000000002e00000000106c000000003e000000041c00000000068000000005000000000000200000000000000000
  ⟨⟨0,-1,0⟩,v115,maskBits,(half3x7.extend v115 maskBits [210] (by decide +kernel)).lower⟩

def half3x9 : Region geometry :=
  let maskBits : ℕ := 0x70000000086c0000000006e00000000106c000000003e000000041c00000000068000000005000000000000200000000000000000
  ⟨⟨0,-1,0⟩,v186,maskBits,(half3x8.extend v186 maskBits [334] (by decide +kernel)).lower⟩

def half3x10 : Region geometry :=
  let maskBits : ℕ := 0x78000000086c0000000006e00000000106c000000003e000000041c00000000068000000005000000000000200000000000000000
  ⟨⟨0,-1,0⟩,v228,maskBits,(half3x9.extend v228 maskBits [415] (by decide +kernel)).lower⟩

def half3x11 : Region geometry :=
  let maskBits : ℕ := 0x78000000086c0000000006e00000000106c600000003e000000041c00000000068000000005000000000000200000000000000000
  ⟨⟨0,-1,0⟩,v152,maskBits,(half3x10.extend v152 maskBits [277,278] (by decide +kernel)).lower⟩

def half3x12 : Region geometry :=
  let maskBits : ℕ := 0x78400000086c0000000006e00000000106c600000003e000000041c00000000068000000005000000000000200000000000000000
  ⟨⟨0,-1,0⟩,v227,maskBits,(half3x11.extend v227 maskBits [410] (by decide +kernel)).lower⟩

def half3x13 : Region geometry :=
  let maskBits : ℕ := 0x78600000386c0000000046e00000000706c600000007e000000041e0000000006c000000005000000000000200000000000000000
  ⟨⟨0,-1,0⟩,v226,maskBits,(half3x12.extend v226 maskBits [158,201,246,293,294,338,384,385,409] (by decide +kernel)).lower⟩

def half3x14 : Region geometry :=
  let maskBits : ℕ := 0x78600000386c4000000046e00000000706c600000007e000000041e0000000006c000000005000000000000200000000000000000
  ⟨⟨0,-1,0⟩,v203,maskBits,(half3x13.extend v203 maskBits [370] (by decide +kernel)).lower⟩

def half3x15 : Region geometry :=
  let maskBits : ℕ := 0x7c600000386fe000000046ff8000000707e780000027f0c00000c1e0000000c1ef000000607f8000000021efc000000000ecc0000
  ⟨⟨0,-1,0⟩,v137,maskBits,(half3x14.extend v137 maskBits [18,19,22,23,25,26,27,66,67,68,70,71,73,74,75,76,81,115,116,117,118,119,121,129,130,156,157,163,164,170,171,211,234,235,240,249,275,276,281,284,323,324,325,326,327,328,369,371,372,373,414] (by decide +kernel)).lower⟩

def half3x16 : Region geometry :=
  let maskBits : ℕ := 0xfc600000786fe0000000c6ff8000000f07e780000027f0c00000c1f0000000c1ef000000607fc000000021efc000000000ece0000
  ⟨⟨0,-1,0⟩,v233,maskBits,(half3x15.extend v233 maskBits [17,114,200,295,339,386,419] (by decide +kernel)).lower⟩

def half3x17 : Region geometry :=
  let maskBits : ℕ := 0xfc680000786ff0000000c6ff8400000f07e7c0000027f0d00000c1f0000001f1ef000003f07fe000000021efe000000000ece4000
  ⟨⟨0,-1,0⟩,v61,maskBits,(half3x16.extend v61 maskBits [14,65,113,128,131,132,133,168,169,172,232,274,318,368,407] (by decide +kernel)).lower⟩

def half3x18 : Region geometry :=
  let maskBits : ℕ := 0xfc680000786ff0000000c6ff8400000f87e7c0000027f0d00000c1f0000001f1ef000003f07fe000000021efe000000000ece4000
  ⟨⟨0,-1,0⟩,v164,maskBits,(half3x17.extend v164 maskBits [291] (by decide +kernel)).lower⟩

def half3x19 : Region geometry :=
  let maskBits : ℕ := 0xfc680000f86ff0000001c6ff8400000f87e7c0000027f0d00000c1f0000001f1ef000003f07fe000000021efe000000000ece4000
  ⟨⟨0,-1,0⟩,v215,maskBits,(half3x18.extend v215 maskBits [340,387] (by decide +kernel)).lower⟩

def half3x20 : Region geometry :=
  let maskBits : ℕ := 0xfc680000f86ff0000001e6ff8400000f87e7c0000027f0d00000c1f0000001f1ef000003f07fe000000021efe400000000ece4000
  ⟨⟨0,-1,0⟩,v33,maskBits,(half3x19.extend v33 maskBits [62,337] (by decide +kernel)).lower⟩

def half3x21 : Region geometry :=
  let maskBits : ℕ := 0xfc680000fc6ff0000003e6ff8400000f87e7c0000027f0d00000c1f0000001f1ef000003f07fe000000021efe400000000ece4000
  ⟨⟨0,-1,0⟩,v190,maskBits,(half3x20.extend v190 maskBits [341,382] (by decide +kernel)).lower⟩

def half3x22 : Region geometry :=
  let maskBits : ℕ := 0xfc680000fc6ff0000003e6ff8400000f87e7c0000027f0d00000c1f0000001f1ef000003f07fe000000031efe400000000ece4000
  ⟨⟨0,-1,0⟩,v48,maskBits,(half3x21.extend v48 maskBits [80] (by decide +kernel)).lower⟩

def half3x23 : Region geometry :=
  let maskBits : ℕ := 0x18fc680000fc6ff0000003e6ffc400000f87e7c0000027f0d00000c1fc000001f1ef000003f07fe000000031efe400000000ece4000
  ⟨⟨0,-1,0⟩,v107,maskBits,(half3x22.extend v107 maskBits [198,199,322,423,424] (by decide +kernel)).lower⟩

def half3x24 : Region geometry :=
  let maskBits : ℕ := 0x38fc680008fc6ff0000003e6ffc400000f87e7c0000027f0d00000c1fc000001f1ef000003f07fe000000031efe400000000ece4000
  ⟨⟨0,-1,0⟩,v236,maskBits,(half3x23.extend v236 maskBits [391,425] (by decide +kernel)).lower⟩

def half3x25 : Region geometry :=
  let maskBits : ℕ := 0x38fc680008fc6ff0000603e6ffc400000f87e7c0000027f0d00000c1fe000001f1ef000003f07fe000000031efe406000000ece4000
  ⟨⟨0,-1,0⟩,v106,maskBits,(half3x24.extend v106 maskBits [53,54,197,349,350] (by decide +kernel)).lower⟩

def half3x26 : Region geometry :=
  let maskBits : ℕ := 0x38fc680088fc6ff0000603e6ffc400000f87e7c0000037f0d00000c9fe000001f1ef000003f07fe000000031efe406000004ece4000
  ⟨⟨0,-1,0⟩,v24,maskBits,(half3x25.extend v24 maskBits [30,207,248,395] (by decide +kernel)).lower⟩

def half3x27 : Region geometry :=
  let maskBits : ℕ := 0x38fc680088fc6ff4000603e6ffc400000f87e7c0040037f0d00000c9fe000001f1ef000803f07fe000000031efe406000004ece4000
  ⟨⟨0,-1,0⟩,v79,maskBits,(half3x26.extend v79 maskBits [143,262,366] (by decide +kernel)).lower⟩

def half3x28 : Region geometry :=
  let maskBits : ℕ := 0x38fc680088fc6ff4000603e6ffc400800f87e7c0240037f0d00000c9fe000001f1ef000903f07fe000000031efe40600001cece4000
  ⟨⟨0,-1,0⟩,v173,maskBits,(half3x27.extend v173 maskBits [31,32,140,265,307] (by decide +kernel)).lower⟩

def half3x29 : Region geometry :=
  let maskBits : ℕ := 0x38fc690088fc6ff4000603e6ffc400800f87e7c0240037f0d00000c9fe000001f1ef000903f07fe000000031efe40600001cece4000
  ⟨⟨0,-1,0⟩,v223,maskBits,(half3x28.extend v223 maskBits [404] (by decide +kernel)).lower⟩

def half3x30 : Region geometry :=
  let maskBits : ℕ := 0x38fc690088fc6ff4000603e6ffc400800f87e7c0240037f0d00000c9fe000001f1ef000903f07fe000008031efe40600001cece4000
  ⟨⟨0,-1,0⟩,v50,maskBits,(half3x29.extend v50 maskBits [91] (by decide +kernel)).lower⟩

def half3x31 : Region geometry :=
  let maskBits : ℕ := 0x38fc690088fc7ff4000603e6ffc408800f87e7c0240037f0d00000c9fe000001f1ef000903f07fe000008031efe40600001cece4000
  ⟨⟨0,-1,0⟩,v172,maskBits,(half3x30.extend v172 maskBits [311,376] (by decide +kernel)).lower⟩

def half3x32 : Region geometry :=
  let maskBits : ℕ := 0x38fc694088fc7ff4000603e6ffc408800f87e7c0340037f0d00000c9fe000001f1ef001903f07fe000008031efe40600001cece4000
  ⟨⟨0,-1,0⟩,v81,maskBits,(half3x31.extend v81 maskBits [144,264,402] (by decide +kernel)).lower⟩

def half3x33 : Region geometry :=
  let maskBits : ℕ := 0x38fc694088fc7ff4000603e6ffc40e800f87e7c0340037f0d06000c9fe000001f1ef001903f07fe00040c031efe40600001cece4000
  ⟨⟨0,-1,0⟩,v121,maskBits,(half3x32.extend v121 maskBits [90,98,225,226,309,310] (by decide +kernel)).lower⟩

def half3x34 : Region geometry :=
  let maskBits : ℕ := 0x1038fc694088fc7ff4000603e6ffc40e800f87e7c0340037f0d06000c9fe400021f1ef001903f07fe00040c031efe40600001cece4000
  ⟨⟨0,-1,0⟩,v103,maskBits,(half3x33.extend v103 maskBits [177,194,432] (by decide +kernel)).lower⟩

def half3x35 : Region geometry :=
  let maskBits : ℕ := 0x1038fc694088fc7ff4004603e6ffc40e800f87e7c03c4037f0d06000c9fe400021f1ef007903f07fe00047c031efe40600001cece4000
  ⟨⟨0,-1,0⟩,v197,maskBits,(half3x34.extend v197 maskBits [92,93,94,145,146,258,263,354] (by decide +kernel)).lower⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Spatial
