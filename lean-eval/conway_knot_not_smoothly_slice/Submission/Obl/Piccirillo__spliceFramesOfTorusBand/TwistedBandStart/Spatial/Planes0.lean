-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedBandStart/Spatial/Planes0.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Spatial.Edges

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Spatial

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def half0x0 : Region geometry :=
  let maskBits : ℕ := 0x8000000000000020000000000000000000000000000000000000000000
  ⟨⟨1,0,0⟩,v99,maskBits,(region geometry ⟨1,0,0⟩ v99 maskBits [173,231] (by decide +kernel)).lower⟩

def half0x1 : Region geometry :=
  let maskBits : ℕ := 0x8040000000000020000000000000000000000000000000000000000000
  ⟨⟨1,0,0⟩,v117,maskBits,(half0x0.extend v117 maskBits [222] (by decide +kernel)).lower⟩

def half0x2 : Region geometry :=
  let maskBits : ℕ := 0xc040000000000020000000000000000000000000000000000000000000
  ⟨⟨1,0,0⟩,v125,maskBits,(half0x1.extend v125 maskBits [230] (by decide +kernel)).lower⟩

def half0x3 : Region geometry :=
  let maskBits : ℕ := 0x4000000000c040000000000020000000000000000000000000000000000000000000
  ⟨⟨1,0,0⟩,v150,maskBits,(half0x2.extend v150 maskBits [270] (by decide +kernel)).lower⟩

def half0x4 : Region geometry :=
  let maskBits : ℕ := 0x4000000000c040100000000420000000004000000000000000000000000000000000
  ⟨⟨1,0,0⟩,v116,maskBits,(half0x3.extend v116 maskBits [134,178,212] (by decide +kernel)).lower⟩

def half0x5 : Region geometry :=
  let maskBits : ℕ := 0x2000000000004000000000c040100000000420000000004000000000000000000000000000000000
  ⟨⟨1,0,0⟩,v175,maskBits,(half0x4.extend v175 maskBits [317] (by decide +kernel)).lower⟩

def half0x6 : Region geometry :=
  let maskBits : ℕ := 0x2000000000084000000000c040100000000420000000004000000000000000000000000000000000
  ⟨⟨1,0,0⟩,v151,maskBits,(half0x5.extend v151 maskBits [275] (by decide +kernel)).lower⟩

def half0x7 : Region geometry :=
  let maskBits : ℕ := 0x2000000000084000000000c040100000000420000000006000000000001000000000000000000000
  ⟨⟨1,0,0⟩,v74,maskBits,(half0x6.extend v74 maskBits [84,133] (by decide +kernel)).lower⟩

def half0x8 : Region geometry :=
  let maskBits : ℕ := 0x10000000000002000000000084000000000c040100000000420000000006000000000001000000000000000000000
  ⟨⟨1,0,0⟩,v202,maskBits,(half0x7.extend v202 maskBits [368] (by decide +kernel)).lower⟩

def half0x9 : Region geometry :=
  let maskBits : ℕ := 0x80000000018000000000006000000000086000000000c04010000000042000000000e000000000001800000000008000000000
  ⟨⟨1,0,0⟩,v200,maskBits,(half0x8.extend v200 maskBits [39,83,135,269,318,367,407] (by decide +kernel)).lower⟩

def half0x10 : Region geometry :=
  let maskBits : ℕ := 0x280000000038000000000006000000000086000000000c04010000000042000000000e000000000001800000000008000000000
  ⟨⟨1,0,0⟩,v227,maskBits,(half0x9.extend v227 maskBits [369,409] (by decide +kernel)).lower⟩

def half0x11 : Region geometry :=
  let maskBits : ℕ := 0x280000000038000000000006000000000086000000000c04010000000042000000000f000000000001800000000008000000000
  ⟨⟨1,0,0⟩,v73,maskBits,(half0x10.extend v73 maskBits [132] (by decide +kernel)).lower⟩

def half0x12 : Region geometry :=
  let maskBits : ℕ := 0x680000000038000000000006000000000086000000000c04010000000042000000000f000000000001800000000008000000000
  ⟨⟨1,0,0⟩,v228,maskBits,(half0x11.extend v228 maskBits [410] (by decide +kernel)).lower⟩

def half0x13 : Region geometry :=
  let maskBits : ℕ := 0x680000000038000000000006000000000386000000000c04018000000042000000000f800000000001800000000008000000000
  ⟨⟨1,0,0⟩,v153,maskBits,(half0x12.extend v153 maskBits [131,211,276,277] (by decide +kernel)).lower⟩

def half0x14 : Region geometry :=
  let maskBits : ℕ := 0x6800000000380000000000860000000003a6000000000c0401c000000042000000000f800000000001800000000008000000000
  ⟨⟨1,0,0⟩,v114,maskBits,(half0x13.extend v114 maskBits [210,273,323] (by decide +kernel)).lower⟩

def half0x15 : Region geometry :=
  let maskBits : ℕ := 0x6800000000380000000000860000000003a6000000001c0401c000000043000000000f800000000001800000000008000000000
  ⟨⟨1,0,0⟩,v128,maskBits,(half0x14.extend v128 maskBits [172,232] (by decide +kernel)).lower⟩

def half0x16 : Region geometry :=
  let maskBits : ℕ := 0x6800000000380800000000870000000003a6000000005c0401c000000043800000000f800000000003c00000000008000000000
  ⟨⟨1,0,0⟩,v199,maskBits,(half0x15.extend v199 maskBits [82,85,171,234,316,359] (by decide +kernel)).lower⟩

def half0x17 : Region geometry :=
  let maskBits : ℕ := 0x6800000000780800000001870000000007a6000000007c0401c000000043800000000f800000000003c00000000008000000000
  ⟨⟨1,0,0⟩,v179,maskBits,(half0x16.extend v179 maskBits [233,278,324,370] (by decide +kernel)).lower⟩

def half0x18 : Region geometry :=
  let maskBits : ℕ := 0x6800000000780800000001870000000007a6800000007c0401c000000043800000000f800000000003c00000000008000000000
  ⟨⟨1,0,0⟩,v147,maskBits,(half0x17.extend v147 maskBits [267] (by decide +kernel)).lower⟩

def half0x19 : Region geometry :=
  let maskBits : ℕ := 0x6800000000780800000001870000000007a6c00000007c0401c000000043800000000f800000000003c00000000008000000000
  ⟨⟨1,0,0⟩,v146,maskBits,(half0x18.extend v146 maskBits [266] (by decide +kernel)).lower⟩

def half0x20 : Region geometry :=
  let maskBits : ℕ := 0x6800000000780800000001870000000007a7c00000007c0401c000000043800000002f800000000003c00000000008000000000
  ⟨⟨1,0,0⟩,v79,maskBits,(half0x19.extend v79 maskBits [137,268] (by decide +kernel)).lower⟩

def half0x21 : Region geometry :=
  let maskBits : ℕ := 0x6a00000000780800000001870000000007a7c00000007c0401c000000043800000002f800000000003c00000000008000000000
  ⟨⟨1,0,0⟩,v224,maskBits,(half0x20.extend v224 maskBits [405] (by decide +kernel)).lower⟩

def half0x22 : Region geometry :=
  let maskBits : ℕ := 0x6a00000000780800000001872000000007a7c00000007c0403c00000004380000000efc00000000003c00000000008000000000
  ⟨⟨1,0,0⟩,v173,maskBits,(half0x21.extend v173 maskBits [130,138,139,213,313] (by decide +kernel)).lower⟩

def half0x23 : Region geometry :=
  let maskBits : ℕ := 0x6a0000000078080000000187a000000007a7c00000007c0403c00000004380000000efc00000000007c00000000008000000000
  ⟨⟨1,0,0⟩,v50,maskBits,(half0x22.extend v50 maskBits [86,315] (by decide +kernel)).lower⟩

def half0x24 : Region geometry :=
  let maskBits : ℕ := 0x6f0000000078080000000187a000000007a7c00000007c0403c00000004380000000efc0000000000fe0000000003e000000000
  ⟨⟨1,0,0⟩,v223,maskBits,(half0x23.extend v223 maskBits [37,38,40,41,81,87,404,406] (by decide +kernel)).lower⟩

def half0x25 : Region geometry :=
  let maskBits : ℕ := 0x6f0000000078080000000187a000000007a7c00000007c0c03c00000004380000000efc0000000000fe0000000003e000000000
  ⟨⟨1,0,0⟩,v119,maskBits,(half0x24.extend v119 maskBits [223] (by decide +kernel)).lower⟩

def half0x26 : Region geometry :=
  let maskBits : ℕ := 0x6f80000000f8080000000187a000000007a7c00000007c0c03c00000004380000000efc0000000000fe0000000003e000000000
  ⟨⟨1,0,0⟩,v222,maskBits,(half0x25.extend v222 maskBits [371,403] (by decide +kernel)).lower⟩

def half0x27 : Region geometry :=
  let maskBits : ℕ := 0x6f80000000f8080000000187b000000007a7c00000007e0c03c0000000c380000000efc0000000000fe0000000003e100000000
  ⟨⟨1,0,0⟩,v172,maskBits,(half0x26.extend v172 maskBits [32,179,229,312] (by decide +kernel)).lower⟩

def half0x28 : Region geometry :=
  let maskBits : ℕ := 0x6f80000000f8080000000187b000000007a7c00000007e0c03c0000000c380000000efc0000000001fe0000000003e100000000
  ⟨⟨1,0,0⟩,v51,maskBits,(half0x27.extend v51 maskBits [88] (by decide +kernel)).lower⟩

def half0x29 : Region geometry :=
  let maskBits : ℕ := 0x6f80000000f80c0000000187b000000007a7c00000007e0c03c0000000c380000000efc0000000001fe0000000003e100000000
  ⟨⟨1,0,0⟩,v198,maskBits,(half0x28.extend v198 maskBits [358] (by decide +kernel)).lower⟩

def half0x30 : Region geometry :=
  let maskBits : ℕ := 0x1000006fc0000001f80c0000000187b000000007a7c00000007f9c03c0000000c380000000efc0000000001fe0000000003e100000000
  ⟨⟨1,0,0⟩,v122,maskBits,(half0x29.extend v122 maskBits [224,227,228,372,402,432] (by decide +kernel)).lower⟩

def half0x31 : Region geometry :=
  let maskBits : ℕ := 0x1000006fc0000001f80c0000000187b000000027a7c00000007f9c03c0000003c380000000efe0000000001fe0000000003e100000000
  ⟨⟨1,0,0⟩,v155,maskBits,(half0x30.extend v155 maskBits [129,180,181,281] (by decide +kernel)).lower⟩

def half0x32 : Region geometry :=
  let maskBits : ℕ := 0x1000006fc0000001f80c0000000187b000000027a7c00000007f9c03c0000003e380000000efe0000000001ff1000000003e100000000
  ⟨⟨1,0,0⟩,v43,maskBits,(half0x31.extend v43 maskBits [76,80,177] (by decide +kernel)).lower⟩

def half0x33 : Region geometry :=
  let maskBits : ℕ := 0x1000006fc0000001f80c0000000787b000000027a7c00000007f9c03c0000003e380000000efe0000000001ff1000000003e100000000
  ⟨⟨1,0,0⟩,v181,maskBits,(half0x32.extend v181 maskBits [325,326] (by decide +kernel)).lower⟩

def half0x34 : Region geometry :=
  let maskBits : ℕ := 0x1000006fc0000001f80e0000000787b000000027a7e00000007ffc03c0000007e380000001efe0000000001ff1800000003e100000000
  ⟨⟨1,0,0⟩,v197,maskBits,(half0x33.extend v197 maskBits [75,140,182,225,226,265,357] (by decide +kernel)).lower⟩

def half0x35 : Region geometry :=
  let maskBits : ℕ := 0x1000006fc0000001f80e0000000787b000000027a7e00000007ffc03c0000007e380000001efe0000000001ff180000000be100000000
  ⟨⟨1,0,0⟩,v26,maskBits,(half0x34.extend v26 maskBits [43] (by decide +kernel)).lower⟩

def half0x36 : Region geometry :=
  let maskBits : ℕ := 0x1000006fc0000001f80e00000007c7b800000027a7e0000000fffc03c0000007e380000001efe0000000001ff180000000be100000000
  ⟨⟨1,0,0⟩,v130,maskBits,(half0x35.extend v130 maskBits [235,311,322] (by decide +kernel)).lower⟩

def half0x37 : Region geometry :=
  let maskBits : ℕ := 0x1000006fc0000001f80e40000007c7b800000027a7e0000000fffc03c0000007e380000001efe0000000001ff180000000be100000000
  ⟨⟨1,0,0⟩,v196,maskBits,(half0x36.extend v196 maskBits [354] (by decide +kernel)).lower⟩

def half0x38 : Region geometry :=
  let maskBits : ℕ := 0x1000006fc0000001f80fc0000007c7b800000027a7f0000020fffc03c0000007e3e0000011efe0000000011ff180000003fe180000000
  ⟨⟨1,0,0⟩,v81,maskBits,(half0x37.extend v81 maskBits [31,42,44,45,92,144,169,170,241,264,355,356] (by decide +kernel)).lower⟩

def half0x39 : Region geometry :=
  let maskBits : ℕ := 0x11400086fc4000003f80fe000000fc7bc00000067a7f8000060fffc03c1008007e3e1000031efe0400000031ff1c0000083fe188000000
  ⟨⟨1,0,0⟩,v237,maskBits,(half0x38.extend v237 maskBits [27,51,74,93,122,145,164,195,204,242,263,282,310,327,353,373,398,415,430,436] (by decide +kernel)).lower⟩

def half0x40 : Region geometry :=
  let maskBits : ℕ := 0x11400086fe4000007fc0fe000000fc7bc00000067e7f8000060fffc03c1008007e3f1000031eff0400000035ff1c0000083fe1c8000000
  ⟨⟨1,0,0⟩,v208,maskBits,(half0x39.extend v208 maskBits [30,90,128,168,274,366,374,401] (by decide +kernel)).lower⟩

def half0x41 : Region geometry :=
  let maskBits : ℕ := 0x11400086fe4000007fc0fe000000fc7be00000067e7f8000060fffc03c1008007e3f1000031eff0400000035ff1c0000083fe1c8000000
  ⟨⟨1,0,0⟩,v169,maskBits,(half0x40.extend v169 maskBits [309] (by decide +kernel)).lower⟩

def half0x42 : Region geometry :=
  let maskBits : ℕ := 0x11400086fe4000007fc0fe000000fc7be000000e7e7f80000e0fffc03c1008007e3f1800031eff0600000075ff1c0000083fe1c8000000
  ⟨⟨1,0,0⟩,v157,maskBits,(half0x41.extend v157 maskBits [94,121,163,243,283] (by decide +kernel)).lower⟩

def half0x43 : Region geometry :=
  let maskBits : ℕ := 0x11400086fe4000007fc0fe000000fc7be000000e7e7f80000e0fffc03c1008007e3f1800031eff0600000075ff1e0000083fe1c8000000
  ⟨⟨1,0,0⟩,v40,maskBits,(half0x42.extend v40 maskBits [73] (by decide +kernel)).lower⟩

def half0x44 : Region geometry :=
  let maskBits : ℕ := 0x11400086fe4000007fc0fe000001fc7be000000e7e7f80000e0fffc03c1008007e3f1800031eff0600000075ff1e0000083fe1c8000000
  ⟨⟨1,0,0⟩,v183,maskBits,(half0x43.extend v183 maskBits [328] (by decide +kernel)).lower⟩

def half0x45 : Region geometry :=
  let maskBits : ℕ := 0x11400086fe4000027fc0fe000003fc7be000000e7e7f80000e0fffc03c1008007e3f1800031eff0600000075ff1e0000083fe1c8000000
  ⟨⟨1,0,0⟩,v209,maskBits,(half0x44.extend v209 maskBits [329,377] (by decide +kernel)).lower⟩

def half0x46 : Region geometry :=
  let maskBits : ℕ := 0x11400086fe4000027fc0fe000003fc7be000000e7e7f80000e0fffc03c1008007e3f1800031eff0700000075ff1e0000083fe1c8000000
  ⟨⟨1,0,0⟩,v67,maskBits,(half0x45.extend v67 maskBits [120] (by decide +kernel)).lower⟩

def half0x47 : Region geometry :=
  let maskBits : ℕ := 0x11400086fe400002ffc0fe000003fc7be000001e7e7f80000e0fffc03c1008007e3f1800031eff0700000075ff1e0000083fe1c8000000
  ⟨⟨1,0,0⟩,v158,maskBits,(half0x46.extend v158 maskBits [284,375] (by decide +kernel)).lower⟩

def half0x48 : Region geometry :=
  let maskBits : ℕ := 0x11400186fe600002ffc0fe000007fc7be000003e7e7f80000e0fffc03c1018007e3f1800031eff0780000075ff1ec000083fe1ce000000
  ⟨⟨1,0,0⟩,v106,maskBits,(half0x47.extend v106 maskBits [25,26,70,71,119,196,285,330,397,416] (by decide +kernel)).lower⟩

def half0x49 : Region geometry :=
  let maskBits : ℕ := 0x11400386fe600006ffc0fe000007fc7be000003e7e7f80000e0fffc03c1018007e3f1800031eff0780000075ff1ec000083fe1ce000000
  ⟨⟨1,0,0⟩,v231,maskBits,(half0x48.extend v231 maskBits [378,417] (by decide +kernel)).lower⟩

def half0x50 : Region geometry :=
  let maskBits : ℕ := 0x11400386fe600006ffc0fe800007fc7be000003e7e7f80000e0fffc03c1818007e3f1800031eff0780000075ff1ec000083fe1ce000000
  ⟨⟨1,0,0⟩,v194,maskBits,(half0x49.extend v194 maskBits [203,351] (by decide +kernel)).lower⟩

def half0x51 : Region geometry :=
  let maskBits : ℕ := 0x11400386fe600006ffc0fe800007fc7be000003e7e7f80000e0fffc03c1818007e3f1800031eff0780000075ff1ee000083fe1ce000000
  ⟨⟨1,0,0⟩,v38,maskBits,(half0x50.extend v38 maskBits [69] (by decide +kernel)).lower⟩

def half0x52 : Region geometry :=
  let maskBits : ℕ := 0x11400386fe600006ffc0fe80000ffc7be000003e7e7f80000e0fffc03c1818007e3f1800031eff0780000075ff1ee000083fe1ce000000
  ⟨⟨1,0,0⟩,v185,maskBits,(half0x51.extend v185 maskBits [331] (by decide +kernel)).lower⟩

def half0x53 : Region geometry :=
  let maskBits : ℕ := 0x11400386fe600006ffc0fec0002ffc7be000003e7e7f80000e0fffc03c1818007e3f1800031eff0780000075ff1ef000083fe1ce000000
  ⟨⟨1,0,0⟩,v193,maskBits,(half0x52.extend v193 maskBits [68,333,350] (by decide +kernel)).lower⟩

def half0x54 : Region geometry :=
  let maskBits : ℕ := 0x11400386fe700006ffc0fec0002ffc7be000003e7e7f80001e0fffc03c1c18007e3f1c00031eff0780000075ff1ef000083fe1ce000000
  ⟨⟨1,0,0⟩,v218,maskBits,(half0x53.extend v218 maskBits [162,202,244,396] (by decide +kernel)).lower⟩

def half0x55 : Region geometry :=
  let maskBits : ℕ := 0x11400386fe700006ffc0fec0002ffc7be000003e7e7f80001e0fffc03c9c18807e3f1e00031eff0780000075ff1ef000083fe1ce000000
  ⟨⟨1,0,0⟩,v90,maskBits,(half0x54.extend v90 maskBits [161,191,207] (by decide +kernel)).lower⟩

def half0x56 : Region geometry :=
  let maskBits : ℕ := 0x11400386fe700006ffc0fec0002ffc7be000003e7e7f80001f0fffc03c9c18807e3f1e00031eff0780000075ff1ef000083fe1ce000000
  ⟨⟨1,0,0⟩,v135,maskBits,(half0x55.extend v135 maskBits [240] (by decide +kernel)).lower⟩

def half0x57 : Region geometry :=
  let maskBits : ℕ := 0x11400386fe700006ffc0fec0002ffc7be000003e7e7f84003f0fffc03c9c18807e3f1e80031eff0780000075ff1ef000083fe1ce000000
  ⟨⟨1,0,0⟩,v142,maskBits,(half0x56.extend v142 maskBits [159,245,258] (by decide +kernel)).lower⟩

def half0x58 : Region geometry :=
  let maskBits : ℕ := 0x11400386fe700006ffc0fec0002ffc7be000003e7e7fc4003f0fffc03c9c18807e3f1e80039eff0780000075ff1ef000083fe1ce000000
  ⟨⟨1,0,0⟩,v83,maskBits,(half0x57.extend v83 maskBits [143,262] (by decide +kernel)).lower⟩

def half0x59 : Region geometry :=
  let maskBits : ℕ := 0x11400786fe700006ffc0fec0002ffc7be000003e7e7fc4003f0fffc03c9c18807e3f1e80079eff0780000075ff1ef000083fe1ce000000
  ⟨⟨1,0,0⟩,v232,maskBits,(half0x58.extend v232 maskBits [146,418] (by decide +kernel)).lower⟩

def half0x60 : Region geometry :=
  let maskBits : ℕ := 0x11400786fe700006ffc0fec0002ffc7be000007e7e7fc4003f0fffc03c9e78807e3f1e80079eff07c0000075ff1ef000083fe1ce000000
  ⟨⟨1,0,0⟩,v108,maskBits,(half0x59.extend v108 maskBits [118,197,198,201,286] (by decide +kernel)).lower⟩

def half0x61 : Region geometry :=
  let maskBits : ℕ := 0x11480786fe700006ffc0fec0002ffc7be000107e7e7fc4003f0fffc03c9e78807e3f1e80079eff07e0000075ff1ef000083fe1ce000000
  ⟨⟨1,0,0⟩,v236,maskBits,(half0x60.extend v236 maskBits [117,292,427] (by decide +kernel)).lower⟩

def half0x62 : Region geometry :=
  let maskBits : ℕ := 0x11480786fe780006ffc0fec0002ffc7be000107e7e7fc4003f0fffc03c9e78807e3f1e80079eff07e0000075ff1ef000083fe1ce000000
  ⟨⟨1,0,0⟩,v217,maskBits,(half0x61.extend v217 maskBits [395] (by decide +kernel)).lower⟩

def half0x63 : Region geometry :=
  let maskBits : ℕ := 0x114a0786fe780086ffc0fee0002ffc7bf000307e7e7fc4007f0fffc03c9e78807e3f1ec0079eff07f0000075ff1ef000083fe1ce000000
  ⟨⟨1,0,0⟩,v136,maskBits,(half0x62.extend v136 maskBits [116,158,246,293,308,349,383,425] (by decide +kernel)).lower⟩

def half0x64 : Region geometry :=
  let maskBits : ℕ := 0x114b0786fe780086ffc0fee0002ffc7bf000707e7e7fc4007f0fffc03c9e78807e3f1ec0079eff07f0000075ff1ef000083fe1ce000000
  ⟨⟨1,0,0⟩,v162,maskBits,(half0x63.extend v162 maskBits [294,424] (by decide +kernel)).lower⟩

def half0x65 : Region geometry :=
  let maskBits : ℕ := 0x114b0786fe780086ffc0fee0002ffc7bf000707e7e7fc6007f0fffc03c9e78807e3f1ec00f9eff07f8000875ff1ef000083fe1ce000000
  ⟨⟨1,0,0⟩,v84,maskBits,(half0x64.extend v84 maskBits [99,115,147,257] (by decide +kernel)).lower⟩

def half0x66 : Region geometry :=
  let maskBits : ℕ := 0x114b0786fe780086ffc0fee0006ffc7bf000707e7e7fc6007f0fffc03c9e78807e3f1ec00f9eff07f8000875ff1ef000083fe1ce000000
  ⟨⟨1,0,0⟩,v186,maskBits,(half0x65.extend v186 maskBits [334] (by decide +kernel)).lower⟩

def half0x67 : Region geometry :=
  let maskBits : ℕ := 0x114b0786fe780086ffc0fee0006ffc7bf040707e7e7fc6007f0fffc03c9e78807e3f1ec00f9eff07f8000875ff1ef000083fe1ce000000
  ⟨⟨1,0,0⟩,v167,maskBits,(half0x66.extend v167 maskBits [302] (by decide +kernel)).lower⟩

def half0x68 : Region geometry :=
  let maskBits : ℕ := 0x114b0786fe780086ffc0fee0006ffc7bf840707e7e7fc6007f0fffc03c9e78807e3f1ec00f9eff07f800787dff1ef800783fe1cec00000
  ⟨⟨1,0,0⟩,v58,maskBits,(half0x67.extend v58 maskBits [22,23,52,53,54,67,91,100,101,102,307] (by decide +kernel)).lower⟩

def half0x69 : Region geometry :=
  let maskBits : ℕ := 0x114b0786fe788386ffc0fef0006ffc7bf840707e7e7fc6007f0fffc03c9ff8807e3f1ec00f9eff07f800787dff1ef800783fe1cec00000
  ⟨⟨1,0,0⟩,v213,maskBits,(half0x68.extend v213 maskBits [199,200,348,384,385,391] (by decide +kernel)).lower⟩

def half0x70 : Region geometry :=
  let maskBits : ℕ := 0x114b8f86fe788386ffc0fef0846ffc7bf840707e7e7fc6007f0fffc03c9ff8807e3f1ec00f9eff07f800787dff1efc00783fe1cec00000
  ⟨⟨1,0,0⟩,v190,maskBits,(half0x69.extend v190 maskBits [66,338,343,419,423] (by decide +kernel)).lower⟩

def half0x71 : Region geometry :=
  let maskBits : ℕ := 0x114b8f86fe78c386ffc0fef0a46ffc7bf840707e7e7fc6007f0fffc03c9ff8807e3f1ec00f9eff07f8007c7dff1efc407c3fe1cec00000
  ⟨⟨1,0,0⟩,v189,maskBits,(half0x70.extend v189 maskBits [50,62,98,341,390] (by decide +kernel)).lower⟩

def half1x0 : Region geometry :=
  let maskBits : ℕ := 0x400000000000000000000000000000000000000000000000000000000000000
  ⟨⟨-1,0,0⟩,v137,maskBits,(region geometry ⟨-1,0,0⟩ v137 maskBits [250] (by decide +kernel)).lower⟩

def half1x1 : Region geometry :=
  let maskBits : ℕ := 0x400000000000000000000000800000000000000000000000000000000000000
  ⟨⟨-1,0,0⟩,v88,maskBits,(half1x0.extend v88 maskBits [155] (by decide +kernel)).lower⟩

def half1x2 : Region geometry :=
  let maskBits : ℕ := 0x300000000000400000000000000000000000800000000001000000000000000000000000000
  ⟨⟨-1,0,0⟩,v165,maskBits,(half1x1.extend v165 maskBits [108,296,297] (by decide +kernel)).lower⟩

def half1x3 : Region geometry :=
  let maskBits : ℕ := 0x300000000000400000000000000000000000800000000001800000000000000000000000000
  ⟨⟨-1,0,0⟩,v60,maskBits,(half1x2.extend v60 maskBits [107] (by decide +kernel)).lower⟩

def half1x4 : Region geometry :=
  let maskBits : ℕ := 0x300000000000400000000000000000000000800000000001c00000000000000000000000000
  ⟨⟨-1,0,0⟩,v59,maskBits,(half1x3.extend v59 maskBits [106] (by decide +kernel)).lower⟩

def half1x5 : Region geometry :=
  let maskBits : ℕ := 0x1300000000000c00000000000000000000000800000000001c00000000000000000000000000
  ⟨⟨-1,0,0⟩,v139,maskBits,(half1x4.extend v139 maskBits [251,300] (by decide +kernel)).lower⟩

def half1x6 : Region geometry :=
  let maskBits : ℕ := 0x1300000000000c00000000000000000000000c00000000001c00000000000000000000000000
  ⟨⟨-1,0,0⟩,v86,maskBits,(half1x5.extend v86 maskBits [154] (by decide +kernel)).lower⟩

def half1x7 : Region geometry :=
  let maskBits : ℕ := 0x10000000001300000000008c00000000000000000000000e00000000001c00000000010000000000000000
  ⟨⟨-1,0,0⟩,v189,maskBits,(half1x6.extend v189 maskBits [64,153,255,340] (by decide +kernel)).lower⟩

def half1x8 : Region geometry :=
  let maskBits : ℕ := 0x8000000000010000000001300000000008c00000000000000000000000e00000000001c00000000010000000000000000
  ⟨⟨-1,0,0⟩,v215,maskBits,(half1x7.extend v215 maskBits [387] (by decide +kernel)).lower⟩

def half1x9 : Region geometry :=
  let maskBits : ℕ := 0x8000000000030000000001300000000008c00000000000000000000000e00000000001c00000000010000000000000000
  ⟨⟨-1,0,0⟩,v190,maskBits,(half1x8.extend v190 maskBits [341] (by decide +kernel)).lower⟩

def half1x10 : Region geometry :=
  let maskBits : ℕ := 0xc000000000038000000001300000000008c00000000000000000000000e00000000001c00000000030400000000000000
  ⟨⟨-1,0,0⟩,v213,maskBits,(half1x9.extend v213 maskBits [58,65,339,386] (by decide +kernel)).lower⟩

def half1x11 : Region geometry :=
  let maskBits : ℕ := 0xc0000000000b8000000001300000000008c00000000000000000000000e00000000001c00000000030600000000006000
  ⟨⟨-1,0,0⟩,v191,maskBits,(half1x10.extend v191 maskBits [13,14,57,343] (by decide +kernel)).lower⟩

def half1x12 : Region geometry :=
  let maskBits : ℕ := 0x4c0000000000b8000000001300000000008c00000000000000000000000e00000000001c00000000030600000000006000
  ⟨⟨-1,0,0⟩,v216,maskBits,(half1x11.extend v216 maskBits [390] (by decide +kernel)).lower⟩

def half1x13 : Region geometry :=
  let maskBits : ℕ := 0x4e0000000000b8000000001300000000008c00000000000000000000000e00000000001c00000000030600000000006000
  ⟨⟨-1,0,0⟩,v212,maskBits,(half1x12.extend v212 maskBits [385] (by decide +kernel)).lower⟩

def half1x14 : Region geometry :=
  let maskBits : ℕ := 0x4e0000000000b8000000001300000000008c00000000000000000000000e00000000001e80000000030600000000006000
  ⟨⟨-1,0,0⟩,v58,maskBits,(half1x13.extend v58 maskBits [103,105] (by decide +kernel)).lower⟩

def half1x15 : Region geometry :=
  let maskBits : ℕ := 0x4e0000000000b8000000003300000000008c00000000000000000000000e00000000001ec0000000030600000000006000
  ⟨⟨-1,0,0⟩,v167,maskBits,(half1x14.extend v167 maskBits [102,301] (by decide +kernel)).lower⟩

def half1x16 : Region geometry :=
  let maskBits : ℕ := 0x5e0000000000bc000000003b00000000008c00000000000000000000000e00000000001ec0000000030600000000006000
  ⟨⟨-1,0,0⟩,v186,maskBits,(half1x15.extend v186 maskBits [299,338,388] (by decide +kernel)).lower⟩

def half1x17 : Region geometry :=
  let maskBits : ℕ := 0x1800000005e0000000000bc000000003b00000000008c00000000000000000000000e00000000001ec0000000030600000000006000
  ⟨⟨-1,0,0⟩,v235,maskBits,(half1x16.extend v235 maskBits [423,424] (by decide +kernel)).lower⟩

def half1x18 : Region geometry :=
  let maskBits : ℕ := 0x1800000005f0000000010bc000000003b80000000018e00000000000000000000001f00000000041ee0000000030600000000006000
  ⟨⟨-1,0,0⟩,v192,maskBits,(half1x17.extend v192 maskBits [101,114,152,156,249,256,295,348,384] (by decide +kernel)).lower⟩

def half1x19 : Region geometry :=
  let maskBits : ℕ := 0x180000000df0000000010bc000000007b80000000018e00000000000000000000001f00000000041ef00000000707000000000c7000
  ⟨⟨-1,0,0⟩,v168,maskBits,(half1x18.extend v168 maskBits [12,18,19,56,66,100,302,391] (by decide +kernel)).lower⟩

def half1x20 : Region geometry :=
  let maskBits : ℕ := 0x380000000df0000000010bc000000007bc0000000018e00000000000000000000001f00000000041ef00000000707000000000c7000
  ⟨⟨-1,0,0⟩,v236,maskBits,(half1x19.extend v236 maskBits [294,425] (by decide +kernel)).lower⟩

def half1x21 : Region geometry :=
  let maskBits : ℕ := 0x380000000df0000000010bc000000007be0000000018e00000000000000000000001f00000000041ef00000000707000000000c7000
  ⟨⟨-1,0,0⟩,v160,maskBits,(half1x20.extend v160 maskBits [293] (by decide +kernel)).lower⟩

def half1x22 : Region geometry :=
  let maskBits : ℕ := 0x380000000df0000000010bc000000007be0000000018e00000000000080000000001f00000000041ef00000000707000000000c7000
  ⟨⟨-1,0,0⟩,v108,maskBits,(half1x21.extend v108 maskBits [199] (by decide +kernel)).lower⟩

def half1x23 : Region geometry :=
  let maskBits : ℕ := 0x388000000df0000000010bc000000007bf0000000018e000000000001c0000000001f00000000041ef00000000707000000000c7000
  ⟨⟨-1,0,0⟩,v232,maskBits,(half1x22.extend v232 maskBits [198,200,292,419] (by decide +kernel)).lower⟩

def half1x24 : Region geometry :=
  let maskBits : ℕ := 0x388000000df0000000010bc000000007bf0000000018e000000000001c0000000001f80000000041ef00000000707000000000c7000
  ⟨⟨-1,0,0⟩,v83,maskBits,(half1x23.extend v83 maskBits [151] (by decide +kernel)).lower⟩

def half1x25 : Region geometry :=
  let maskBits : ℕ := 0x388000000df0000000010bc000000007bf000000003ce000000000001c0000000001f80000000041ef00000000707000000000c7000
  ⟨⟨-1,0,0⟩,v142,maskBits,(half1x24.extend v142 maskBits [254,257] (by decide +kernel)).lower⟩

def half1x26 : Region geometry :=
  let maskBits : ℕ := 0x388000000df0000000010bc000000007bf000000003ce400000000001c0000000001f80000000041ef00000000707000000000c7000
  ⟨⟨-1,0,0⟩,v135,maskBits,(half1x25.extend v135 maskBits [246] (by decide +kernel)).lower⟩

def half1x27 : Region geometry :=
  let maskBits : ℕ := 0x388000000df0000000010bc000000007bf000000003ce400000000001c0000000005f880000003c1ef00000000707000000000c7800
  ⟨⟨-1,0,0⟩,v90,maskBits,(half1x26.extend v90 maskBits [11,115,116,117,147,158] (by decide +kernel)).lower⟩

def half1x28 : Region geometry :=
  let maskBits : ℕ := 0x388000008df0000000010bc000000007bf000000003ce400000000001c0000000007f880000003c1ef00000000707000000000c7800
  ⟨⟨-1,0,0⟩,v218,maskBits,(half1x27.extend v218 maskBits [157,395] (by decide +kernel)).lower⟩

def half1x29 : Region geometry :=
  let maskBits : ℕ := 0x388000008df0000000010bc000000007bf000000003ce600000000001c0000000007f880000003c1ef00000000707000000000c7800
  ⟨⟨-1,0,0⟩,v134,maskBits,(half1x28.extend v134 maskBits [245] (by decide +kernel)).lower⟩

def half1x30 : Region geometry :=
  let maskBits : ℕ := 0x388000008df0000000010bc000000007bf000000003ce600000000003c000000000ff880000003c1ef00000000707000000000c7800
  ⟨⟨-1,0,0⟩,v111,maskBits,(half1x29.extend v111 maskBits [159,201] (by decide +kernel)).lower⟩

def half1x31 : Region geometry :=
  let maskBits : ℕ := 0x388000008df0000000030bc000000007bf000000003ce600000000003c000000000ff880000003c1ef00000000707000000000c7800
  ⟨⟨-1,0,0⟩,v193,maskBits,(half1x30.extend v193 maskBits [349] (by decide +kernel)).lower⟩

def half1x32 : Region geometry :=
  let maskBits : ℕ := 0x388000008df0000000030bc400000007bf000000003ce600000000003c000000000ff880000003c1ef00000000707400000000c7800
  ⟨⟨-1,0,0⟩,v185,maskBits,(half1x31.extend v185 maskBits [54,334] (by decide +kernel)).lower⟩

def half1x33 : Region geometry :=
  let maskBits : ℕ := 0x388000008df0000000030be400000007bf000000003ce600000000003c000000000ff880000003c1ef00000000747400000000c7800
  ⟨⟨-1,0,0⟩,v38,maskBits,(half1x32.extend v38 maskBits [62,337] (by decide +kernel)).lower⟩

def half1x34 : Region geometry :=
  let maskBits : ℕ := 0x388000008df0000000070be400000007bf000000003ce600000000003c000000000ff880000003c1ef00000000747400000000c7800
  ⟨⟨-1,0,0⟩,v194,maskBits,(half1x33.extend v194 maskBits [350] (by decide +kernel)).lower⟩

def half1x35 : Region geometry :=
  let maskBits : ℕ := 0x38c000008df8000000070be400000007bf000000003ce600000000007c000000000ff880000003c1ef00000000f47600000000cf800
  ⟨⟨-1,0,0⟩,v210,maskBits,(half1x34.extend v210 maskBits [15,53,67,202,383,418] (by decide +kernel)).lower⟩

def half1x36 : Region geometry :=
  let maskBits : ℕ := 0x38e000018df8000000070be600000007bf000000003cf600000000007c000000000ff880000003c1ef00000000f47600000000cf800
  ⟨⟨-1,0,0⟩,v219,maskBits,(half1x35.extend v219 maskBits [248,333,396,417] (by decide +kernel)).lower⟩

def half1x37 : Region geometry :=
  let maskBits : ℕ := 0x38e000018df8000000070be600000007bf040000003cf600000000007e000000000ff880000003c1ef00000000f47600000000cf800
  ⟨⟨-1,0,0⟩,v158,maskBits,(half1x36.extend v158 maskBits [197,286] (by decide +kernel)).lower⟩

def half1x38 : Region geometry :=
  let maskBits : ℕ := 0x38e000018df8000000070be600000007bf840000003cf600000000007e000000000ff880000003e1ef00000000f47600000000cf800
  ⟨⟨-1,0,0⟩,v67,maskBits,(half1x37.extend v67 maskBits [113,291] (by decide +kernel)).lower⟩

def half1x39 : Region geometry :=
  let maskBits : ℕ := 0x38e000018df8400000070be600000007bf840000003cf600000000007e000000000ff880000003e1ef00000000f47600000000cf800
  ⟨⟨-1,0,0⟩,v209,maskBits,(half1x38.extend v209 maskBits [378] (by decide +kernel)).lower⟩

def half1x40 : Region geometry :=
  let maskBits : ℕ := 0x38e000018df8400000070be640000007bf840000003cf600000000007e000000000ff880000007e1ef00000000f47600000000cf800
  ⟨⟨-1,0,0⟩,v183,maskBits,(half1x39.extend v183 maskBits [118,330] (by decide +kernel)).lower⟩

def half1x41 : Region geometry :=
  let maskBits : ℕ := 0x3ce000018dfc400000070be7c0000007bf860000003cf600000000007e000000000ff880000007e1ef00000002fc7600000000cf800
  ⟨⟨-1,0,0⟩,v157,maskBits,(half1x40.extend v157 maskBits [63,69,285,331,332,382,422] (by decide +kernel)).lower⟩

def half1x42 : Region geometry :=
  let maskBits : ℕ := 0x3ce000018dfc600000070be7c0000107bf860000003cf700000000007e000000004ff88000000fe1ef80000007fc760000002ccfe00
  ⟨⟨-1,0,0⟩,v15,maskBits,(half1x41.extend v15 maskBits [9,10,22,23,25,68,70,99,119,162,244,308,377] (by decide +kernel)).lower⟩

def half1x43 : Region geometry :=
  let maskBits : ℕ := 0xbcf000038dfc6400000f0be7e0000307bf868000007cf78000000000ff00000000cff8c000001fe1efc0000007fc760000002ceff00
  ⟨⟨-1,0,0⟩,v237,maskBits,(half1x42.extend v237 maskBits [8,17,98,120,146,163,196,203,243,258,283,309,329,351,374,397,416,427] (by decide +kernel)).lower⟩

def half1x44 : Region geometry :=
  let maskBits : ℕ := 0x2bcf00003cdfc7400000f0be7e0000307bf878000087cf78000000000ff00000000eff8c000001fe1efc0000007fc760000002ceff00
  ⟨⟨-1,0,0⟩,v144,maskBits,(half1x43.extend v144 maskBits [161,263,284,376,394,429] (by decide +kernel)).lower⟩

def half1x45 : Region geometry :=
  let maskBits : ℕ := 0x2bcf00003cdfc7400002f0be7e0000307bf878000087cf7e000000000ff00000021eff8e000003fe1efc4000007fc760000002ceff00
  ⟨⟨-1,0,0⟩,v130,maskBits,(half1x44.extend v130 maskBits [94,121,145,164,169,241,242,353] (by decide +kernel)).lower⟩

def half1x46 : Region geometry :=
  let maskBits : ℕ := 0x2bcf00003cdfc7400002f0be7e0000707bf878000087cf7e000000000ff00000021eff8e000003fe1efc600000ffc778000002ceff00
  ⟨⟨-1,0,0⟩,v171,maskBits,(half1x45.extend v171 maskBits [51,52,71,93,310] (by decide +kernel)).lower⟩

def half1x47 : Region geometry :=
  let maskBits : ℕ := 0x2bcf00003cdfc7400006f0be7e0000707bf878000187cf7e000000000ff00000021eff8e000003fe1efc600000ffc77c000002ceff00
  ⟨⟨-1,0,0⟩,v145,maskBits,(half1x46.extend v145 maskBits [50,264,354] (by decide +kernel)).lower⟩

def half1x48 : Region geometry :=
  let maskBits : ℕ := 0x2bcf00003cdfc7400006f0be7e8000707bf878000187cf7e000000000ff00000021eff8e000003fe1efc600000ffc77c000002ceff00
  ⟨⟨-1,0,0⟩,v181,maskBits,(half1x47.extend v181 maskBits [327] (by decide +kernel)).lower⟩

def half1x49 : Region geometry :=
  let maskBits : ℕ := 0x2bcf00003cdfc7400006f0be7ec000707bf878000187cf7e000000000ff80000021eff8f000003fe1efc600000ffc77c000002ceff00
  ⟨⟨-1,0,0⟩,v180,maskBits,(half1x48.extend v180 maskBits [144,195,326] (by decide +kernel)).lower⟩

def half1x50 : Region geometry :=
  let maskBits : ℕ := 0x2bcf00003cdfc7400006f0be7ec000707bf878000187cf7e000000000ff80000021eff8f000003fe1efc600002ffc77c000002ceff00
  ⟨⟨-1,0,0⟩,v43,maskBits,(half1x49.extend v43 maskBits [73] (by decide +kernel)).lower⟩

def half1x51 : Region geometry :=
  let maskBits : ℕ := 0x2bcf00003cdfc7400006f0be7ec000707bf87c000187cf7e000000000ff80000021eff8f000003fe1efc600002ffc77c000002ceff00
  ⟨⟨-1,0,0⟩,v155,maskBits,(half1x50.extend v155 maskBits [282] (by decide +kernel)).lower⟩

def half1x52 : Region geometry :=
  let maskBits : ℕ := 0x2bcf00003cdfc7400006f0be7ec000707bf87c000187cf7e000000000ff88000021eff8f000003fe1efc600002ffc77c000002ceff00
  ⟨⟨-1,0,0⟩,v103,maskBits,(half1x51.extend v103 maskBits [191] (by decide +kernel)).lower⟩

def half1x53 : Region geometry :=
  let maskBits : ℕ := 0x6bcf00003cdfc7400006f0fe7fc000707bf87c000187cf7e000400000ffc8040021eff8f000003fe1efc600002ffc77c000002ceff00
  ⟨⟨-1,0,0⟩,v238,maskBits,(half1x52.extend v238 maskBits [182,194,226,328,342,430] (by decide +kernel)).lower⟩

def half1x54 : Region geometry :=
  let maskBits : ℕ := 0x6bcf00003cdfc7600006f0fe7fc000707bf87c000187cf7e000c00000ffc8060021eff8f000007fe1efc60000effc77c200006ceff08
  ⟨⟨-1,0,0⟩,v206,maskBits,(half1x53.extend v206 maskBits [3,26,45,74,75,122,181,227,373] (by decide +kernel)).lower⟩

def half1x55 : Region geometry :=
  let maskBits : ℕ := 0x6bcf00007cdfc7600026f0fe7fc000707bf87c000187cf7e000c00000ffc8060021eff8f000007fe1efc60000effc77c30000eceff0c
  ⟨⟨-1,0,0⟩,v198,maskBits,(half1x54.extend v198 maskBits [2,27,44,357,398] (by decide +kernel)).lower⟩

def half1x56 : Region geometry :=
  let maskBits : ℕ := 0x116bcf00047cdfc760002ef0fe7fc000f07bf87c000187cf7e000e00000ffc8060021eff8f000007fe1efc60000effc77c30000eceff0c
  ⟨⟨-1,0,0⟩,v222,maskBits,(half1x55.extend v222 maskBits [225,311,355,402,432,436] (by decide +kernel)).lower⟩

def half1x57 : Region geometry :=
  let maskBits : ℕ := 0x116bcf00047cdfc770002ef0fe7fc000f07bf87c000187cf7e000e00000ffc8060021eff8f000007fe1efc60000effc77c30000eceff0c
  ⟨⟨-1,0,0⟩,v205,maskBits,(half1x56.extend v205 maskBits [372] (by decide +kernel)).lower⟩

def half1x58 : Region geometry :=
  let maskBits : ℕ := 0x116bcf00047cdfc770002ef0fe7fc000f07bf87c000187cf7e001e00000ffc8070021eff8f000007fe1efc70000effc77c30000eceff0c
  ⟨⟨-1,0,0⟩,v124,maskBits,(half1x57.extend v124 maskBits [92,180,228] (by decide +kernel)).lower⟩

def half1x59 : Region geometry :=
  let maskBits : ℕ := 0x116bcf000c7cdfc770002ef0fe7fc000f07bf87c000187cf7e001f00000ffc8070021eff8f000007fe1efc70000effc77c30000eceff0c
  ⟨⟨-1,0,0⟩,v223,maskBits,(half1x58.extend v223 maskBits [224,403] (by decide +kernel)).lower⟩

def half1x60 : Region geometry :=
  let maskBits : ℕ := 0x116bcf000c7cdfc770002ef0fe7fc000f07bf87c000187cf7e001f00000ffc8070021eff8f000007fe1efc78000effc77c30000eceff0c
  ⟨⟨-1,0,0⟩,v50,maskBits,(half1x59.extend v50 maskBits [91] (by decide +kernel)).lower⟩

def half1x61 : Region geometry :=
  let maskBits : ℕ := 0x116bcf000c7cdfc7f0002ef0fe7fc000f87bf87c000187cf7e001f00000ffc8070021eff8f000007fe1efc78000effc77c30000eceff0c
  ⟨⟨-1,0,0⟩,v173,maskBits,(half1x60.extend v173 maskBits [307,375] (by decide +kernel)).lower⟩

def half1x62 : Region geometry :=
  let maskBits : ℕ := 0x116bcf001c7cdfc7f0002ef0fe7fc001f87bf87c000187cf7e001f80000ffc8070021eff8f000007fe1efc7c000effc77c30000eceff0c
  ⟨⟨-1,0,0⟩,v224,maskBits,(half1x61.extend v224 maskBits [90,223,312,404] (by decide +kernel)).lower⟩

def half1x63 : Region geometry :=
  let maskBits : ℕ := 0x116bcf001c7cdfc7f0002ef0fe7fc001f87bf87c000387cf7e001f80000ffc8070021eff8f900007fe1efc7c000effc77c30000eceff0c
  ⟨⟨-1,0,0⟩,v146,maskBits,(half1x62.extend v146 maskBits [140,143,265] (by decide +kernel)).lower⟩

def half1x64 : Region geometry :=
  let maskBits : ℕ := 0x116bcf001c7cdfc7f0002ef0fe7fc001f87bf87c0003c7cf7e001f80000ffc8070021eff8f900007fe1efc7c000effc77c30000eceff0c
  ⟨⟨-1,0,0⟩,v147,maskBits,(half1x63.extend v147 maskBits [262] (by decide +kernel)).lower⟩

def half1x65 : Region geometry :=
  let maskBits : ℕ := 0x116bcf001c7cdfc7f8002ef0fe7fc001f87bf87c0003c7cf7e001f80000ffc8070021eff8f900007fe1efc7c000effc77c38004eceff0c
  ⟨⟨-1,0,0⟩,v24,maskBits,(half1x64.extend v24 maskBits [30,43,371] (by decide +kernel)).lower⟩

def half1x66 : Region geometry :=
  let maskBits : ℕ := 0x116bcf001c7cdfc7f8006ef0fe7fe003f87bf87e0007c7cf7e001f80000ffc8070021eff8f900007fe1efc7c000effc77c38004eceff0c
  ⟨⟨-1,0,0⟩,v174,maskBits,(half1x65.extend v174 maskBits [266,281,313,325,358] (by decide +kernel)).lower⟩

def half1x67 : Region geometry :=
  let maskBits : ℕ := 0x116bcf001c7cdfc7f8006ef0fe7ff003f87bf87e0007c7cf7f001f80020ffc8070021eff8f900007fe1efc7c000effc77c38004eceff0c
  ⟨⟨-1,0,0⟩,v178,maskBits,(half1x66.extend v178 maskBits [209,240,324] (by decide +kernel)).lower⟩

def half1x68 : Region geometry :=
  let maskBits : ℕ := 0x116bcf001c7cdfc7f8006ef0fe7ff003f87bf87e4007c7cf7f001f80020ffc8070021eff8f900007fe1efc7c000effc77c38004eceff0c
  ⟨⟨-1,0,0⟩,v153,maskBits,(half1x67.extend v153 maskBits [278] (by decide +kernel)).lower⟩

def half1x69 : Region geometry :=
  let maskBits : ℕ := 0x116bcf801e7cdfc7f8406ef0fe7ff003f87bf87e4007c7cf7f001f80020ffc8070021eff8f900007fe1efc7c000effc77c38004eceff0c
  ⟨⟨-1,0,0⟩,v228,maskBits,(half1x68.extend v228 maskBits [366,401,415] (by decide +kernel)).lower⟩

def half1x70 : Region geometry :=
  let maskBits : ℕ := 0x116bcf861e7cdfc7fe40eef0fe7ff803f87bf87e6007c7cf7f001f80020ffc8070021eff8f900007fe1efc7c000effc77c38004eceff0c
  ⟨⟨-1,0,0⟩,v202,maskBits,(half1x69.extend v202 maskBits [277,323,359,369,370,409,410] (by decide +kernel)).lower⟩

def half1x71 : Region geometry :=
  let maskBits : ℕ := 0x116bcf86be7cdfc7ffc0eef0fe7ff813f87bf87e700fc7cf7f0c1f800e1ffc8070021eff8f900007fe1efc7c410effc77c38004eceff0c
  ⟨⟨-1,0,0⟩,v116,maskBits,(half1x70.extend v116 maskBits [80,86,204,210,211,234,235,267,276,316,367,368,405,407] (by decide +kernel)).lower⟩

def half1x72 : Region geometry :=
  let maskBits : ℕ := 0x116bcf86be7cdfc7ffc0eef0fe7ff813f87bf87e780fc7cf7f0c1f800e1ffc8070021eff8f900007fe1efc7c410effc77c38004eceff0c
  ⟨⟨-1,0,0⟩,v150,maskBits,(half1x71.extend v150 maskBits [275] (by decide +kernel)).lower⟩

def half1x73 : Region geometry :=
  let maskBits : ℕ := 0x116bcf86be7cdfc7ffc0eef0fe7ff813f87bf87e786fc7cf7f0c1f800e1ffc8070021eff8f920107fe1efc7c410effc77c38004eceff0c
  ⟨⟨-1,0,0⟩,v76,maskBits,(half1x72.extend v76 maskBits [128,137,269,270] (by decide +kernel)).lower⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Spatial
