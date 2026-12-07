-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedSurvivorStart/Spatial/Planes4.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial.Edges

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def half22x0 : Region geometry :=
  let maskBits : ℕ := 0xb772000000000000000000000000000000000000000000000000000000000000000000000
  ⟨⟨0,1,1⟩,v190,maskBits,(region geometry ⟨0,1,1⟩ v190 maskBits [277,280,281,282,284,285,286,288,289,291] (by decide +kernel)).lower⟩

def half22x1 : Region geometry :=
  let maskBits : ℕ := 0xb772002dde000000000000000000000000000000000000000000000000000000000000000
  ⟨⟨0,1,1⟩,v172,maskBits,(half22x0.extend v172 maskBits [253,254,255,256,258,259,260,262,263,265] (by decide +kernel)).lower⟩

def half22x2 : Region geometry :=
  let maskBits : ℕ := 0xb772002dde000b74000000000000000000000000000000000000000000000000000000000
  ⟨⟨0,1,1⟩,v155,maskBits,(half22x1.extend v155 maskBits [230,232,233,234,236,237,239] (by decide +kernel)).lower⟩

def half22x3 : Region geometry :=
  let maskBits : ℕ := 0xb772002dde000b7720000b378000004000000000000000000000000000000000000000000
  ⟨⟨0,1,1⟩,v132,maskBits,(half22x2.extend v132 maskBits [170,195,196,197,198,200,201,204,205,207,225,228,229] (by decide +kernel)).lower⟩

def half22x4 : Region geometry :=
  let maskBits : ℕ := 0xb772002dde000b7720000b3780000040000001872c8000000000000000000000000000000
  ⟨⟨0,1,1⟩,v91,maskBits,(half22x3.extend v91 maskBits [123,126,127,129,132,133,134,139,140] (by decide +kernel)).lower⟩

def half22x5 : Region geometry :=
  let maskBits : ℕ := 0xb772002dde000b7720000b3780000040000001872c800019cb00000000000000000000000
  ⟨⟨0,1,1⟩,v68,maskBits,(half22x4.extend v68 maskBits [92,93,95,98,99,100,103,104] (by decide +kernel)).lower⟩

def half22x6 : Region geometry :=
  let maskBits : ℕ := 0xb772002dde000b7720000b3780000040000001872c800019cb2018e560000000000000000
  ⟨⟨0,1,1⟩,v51,maskBits,(half22x5.extend v51 maskBits [65,66,68,70,73,74,75,79,80,89] (by decide +kernel)).lower⟩

def half22x7 : Region geometry :=
  let maskBits : ℕ := 0xb772002dde000b7720400b3784000040000001872c80201dcb201ae56000772c800000000
  ⟨⟨0,1,1⟩,v33,maskBits,(half22x6.extend v33 maskBits [35,38,39,41,44,45,46,48,49,50,77,102,113,190,218] (by decide +kernel)).lower⟩

def half22x8 : Region geometry :=
  let maskBits : ℕ := 0xb772002dde000b7720400b7f8400004000000187be80201defa01af7e00077be800010520
  ⟨⟨0,1,1⟩,v13,maskBits,(half22x7.extend v13 maskBits [5,8,10,16,37,40,43,67,69,72,91,94,97,125,128,131,199,202] (by decide +kernel)).lower⟩

def half23x0 : Region geometry :=
  let maskBits : ℕ := 0x800000000000000000000000080000000800000000000000000000
  ⟨⟨0,-1,-1⟩,v53,maskBits,(region geometry ⟨0,-1,-1⟩ v53 maskBits [83,115,215] (by decide +kernel)).lower⟩

def half23x1 : Region geometry :=
  let maskBits : ℕ := 0x800000000000400000000000080000000800000000000000000000
  ⟨⟨0,-1,-1⟩,v105,maskBits,(half23x0.extend v105 maskBits [166] (by decide +kernel)).lower⟩

def half23x2 : Region geometry :=
  let maskBits : ℕ := 0x10800000000000400000000000084000000800000000000000012420
  ⟨⟨0,-1,-1⟩,v13,maskBits,(half23x1.extend v13 maskBits [5,10,13,16,110,220] (by decide +kernel)).lower⟩

def half23x3 : Region geometry :=
  let maskBits : ℕ := 0x30800000000000402000000000184000000800000001082000092420
  ⟨⟨0,-1,-1⟩,v33,maskBits,(half23x2.extend v33 maskBits [19,37,43,48,116,157,221] (by decide +kernel)).lower⟩

def half23x4 : Region geometry :=
  let maskBits : ℕ := 0x30800000000000402000000000184000000821080001082000092420
  ⟨⟨0,-1,-1⟩,v51,maskBits,(half23x3.extend v51 maskBits [67,72,77] (by decide +kernel)).lower⟩

def half23x5 : Region geometry :=
  let maskBits : ℕ := 0x30800000000000402000000000184042080821080001082000092420
  ⟨⟨0,-1,-1⟩,v68,maskBits,(half23x4.extend v68 maskBits [91,97,102] (by decide +kernel)).lower⟩

def half23x6 : Region geometry :=
  let maskBits : ℕ := 0x30800000000000502000000124184042480821280001092000092520
  ⟨⟨0,-1,-1⟩,v91,maskBits,(half23x5.extend v91 maskBits [8,40,69,94,122,125,128,164] (by decide +kernel)).lower⟩

def half23x7 : Region geometry :=
  let maskBits : ℕ := 0x30c14880000000502000000924184042480821280001092000092520
  ⟨⟨0,-1,-1⟩,v132,maskBits,(half23x6.extend v132 maskBits [131,199,203,206,208,214] (by decide +kernel)).lower⟩

def half23x8 : Region geometry :=
  let maskBits : ℕ := 0x488830c14880000000502000000924184042480821280001092000092520
  ⟨⟨0,-1,-1⟩,v155,maskBits,(half23x7.extend v155 maskBits [227,231,235,238] (by decide +kernel)).lower⟩

def half23x9 : Region geometry :=
  let maskBits : ℕ := 0x1220000488830c14880000000502000000924184042480821280001092000092520
  ⟨⟨0,-1,-1⟩,v172,maskBits,(half23x8.extend v172 maskBits [257,261,264] (by decide +kernel)).lower⟩

def half24x0 : Region geometry :=
  let maskBits : ℕ := 0x20800000
  ⟨⟨0,1,-1⟩,v21,maskBits,(region geometry ⟨0,1,-1⟩ v21 maskBits [23,29] (by decide +kernel)).lower⟩

def half24x1 : Region geometry :=
  let maskBits : ℕ := 0x20840000
  ⟨⟨0,1,-1⟩,v13,maskBits,(half24x0.extend v13 maskBits [18] (by decide +kernel)).lower⟩

def half24x2 : Region geometry :=
  let maskBits : ℕ := 0x1000000000000000000000000000002000000000000000000208c0000
  ⟨⟨0,1,-1⟩,v144,maskBits,(half24x1.extend v144 maskBits [19,105,224] (by decide +kernel)).lower⟩

def half24x3 : Region geometry :=
  let maskBits : ℕ := 0x800000000001000000000000000000000000000002000000000002000000208c0000
  ⟨⟨0,1,-1⟩,v176,maskBits,(half24x2.extend v176 maskBits [57,271] (by decide +kernel)).lower⟩

def half25x0 : Region geometry :=
  let maskBits : ℕ := 0x30000010000000900000000018000000004000001800000000000000000000
  ⟨⟨0,-1,1⟩,v158,maskBits,(region geometry ⟨0,-1,1⟩ v158 maskBits [83,84,110,147,148,188,191,220,244,245] (by decide +kernel)).lower⟩

def half25x1 : Region geometry :=
  let maskBits : ℕ := 0xcc00000300000500000009000000000180000000060000018000007e0000000000000
  ⟨⟨0,-1,1⟩,v38,maskBits,(half25x0.extend v38 maskBits [53,54,55,56,57,58,109,222,270,271,274,275] (by decide +kernel)).lower⟩

def half26x0 : Region geometry :=
  let maskBits : ℕ := 0x400000000000000000000
  ⟨⟨244,0,-199⟩,v52,maskBits,(region geometry ⟨244,0,-199⟩ v52 maskBits [82] (by decide +kernel)).lower⟩

def half27x0 : Region geometry :=
  let maskBits : ℕ := 0x40000000000000000000000000000000000000000000000000000000000000000000
  ⟨⟨-244,0,199⟩,v175,maskBits,(region geometry ⟨-244,0,199⟩ v175 maskBits [270] (by decide +kernel)).lower⟩

def half28x0 : Region geometry :=
  let maskBits : ℕ := 0x20000000080000080000002000000020
  ⟨⟨0,244,317⟩,v6,maskBits,(region geometry ⟨0,244,317⟩ v6 maskBits [5,37,67,91,125] (by decide +kernel)).lower⟩

def half29x0 : Region geometry :=
  let maskBits : ℕ := 0x200000000000000000000000000000000000000000
  ⟨⟨0,-244,-317⟩,v105,maskBits,(region geometry ⟨0,-244,-317⟩ v105 maskBits [165] (by decide +kernel)).lower⟩

def half34x0 : Region geometry :=
  let maskBits : ℕ := 0x800000000000000000000000000000000000000000000000000000000000000000000
  ⟨⟨422,-9339,12000⟩,v179,maskBits,(region geometry ⟨422,-9339,12000⟩ v179 maskBits [275] (by decide +kernel)).lower⟩

def half35x0 : Region geometry :=
  let maskBits : ℕ := 0x210000000000000
  ⟨⟨-422,9339,-12000⟩,v36,maskBits,(region geometry ⟨-422,9339,-12000⟩ v36 maskBits [52,57] (by decide +kernel)).lower⟩

def half35x1 : Region geometry :=
  let maskBits : ℕ := 0x210000100000000
  ⟨⟨-422,9339,-12000⟩,v22,maskBits,(half35x0.extend v22 maskBits [32] (by decide +kernel)).lower⟩

def half36x0 : Region geometry :=
  let maskBits : ℕ := 0x1000000000000000000000000000
  ⟨⟨4459,-6000,5055⟩,v69,maskBits,(region geometry ⟨4459,-6000,5055⟩ v69 maskBits [108] (by decide +kernel)).lower⟩

def half37x0 : Region geometry :=
  let maskBits : ℕ := 0x2000002000000200000008800000000008100000000000000000000000000000000000
  ⟨⟨-4459,6000,-5055⟩,v181,maskBits,(region geometry ⟨-4459,6000,-5055⟩ v181 maskBits [140,147,191,195,225,253,277] (by decide +kernel)).lower⟩

def half38x0 : Region geometry :=
  let maskBits : ℕ := 0x4
  ⟨⟨534,10633,-12000⟩,v3,maskBits,(region geometry ⟨534,10633,-12000⟩ v3 maskBits [2] (by decide +kernel)).lower⟩

def half38x1 : Region geometry :=
  let maskBits : ℕ := 0x8000000000004
  ⟨⟨534,10633,-12000⟩,v34,maskBits,(half38x0.extend v34 maskBits [51] (by decide +kernel)).lower⟩

def half39x0 : Region geometry :=
  let maskBits : ℕ := 0x4000000000000c0000000000000000000000000001000000000000000000000000000
  ⟨⟨-534,-10633,12000⟩,v178,maskBits,(region geometry ⟨-534,-10633,12000⟩ v178 maskBits [108,222,223,274] (by decide +kernel)).lower⟩

def half41x0 : Region geometry :=
  let maskBits : ℕ := 0x200000000000000
  ⟨⟨-2449,6784,-12000⟩,v36,maskBits,(region geometry ⟨-2449,6784,-12000⟩ v36 maskBits [57] (by decide +kernel)).lower⟩

def half42x0 : Region geometry :=
  let maskBits : ℕ := 0x4000000000000000000000000000000000000004000000000000000000000
  ⟨⟨4362,3401,-12000⟩,v157,maskBits,(region geometry ⟨4362,3401,-12000⟩ v157 maskBits [86,242] (by decide +kernel)).lower⟩

def half42x1 : Region geometry :=
  let maskBits : ℕ := 0x4000000000000000000000000000000000000004400001000000000000000
  ⟨⟨4362,3401,-12000⟩,v40,maskBits,(half42x0.extend v40 maskBits [60,82] (by decide +kernel)).lower⟩

def half43x0 : Region geometry :=
  let maskBits : ℕ := 0x1000000000000000000000000000000000000000000000
  ⟨⟨-4362,-3401,12000⟩,v116,maskBits,(region geometry ⟨-4362,-3401,12000⟩ v116 maskBits [180] (by decide +kernel)).lower⟩

def half43x1 : Region geometry :=
  let maskBits : ℕ := 0x38000000000000000000001000000000000000000000000000000000000000000000
  ⟨⟨-4362,-3401,12000⟩,v175,maskBits,(half43x0.extend v175 maskBits [267,268,269] (by decide +kernel)).lower⟩

def half43x2 : Region geometry :=
  let maskBits : ℕ := 0x38000000000000100000001000000000000000900000000000000000000000000000
  ⟨⟨-4362,-3401,12000⟩,v77,maskBits,(half43x1.extend v77 maskBits [116,119,212] (by decide +kernel)).lower⟩

def half44x0 : Region geometry :=
  let maskBits : ℕ := 0x4
  ⟨⟨12000,-11197,-10529⟩,v3,maskBits,(region geometry ⟨12000,-11197,-10529⟩ v3 maskBits [2] (by decide +kernel)).lower⟩

def half44x1 : Region geometry :=
  let maskBits : ℕ := 0x400000004
  ⟨⟨12000,-11197,-10529⟩,v23,maskBits,(half44x0.extend v23 maskBits [34] (by decide +kernel)).lower⟩

def half44x2 : Region geometry :=
  let maskBits : ℕ := 0x10200000000000400000004
  ⟨⟨12000,-11197,-10529⟩,v58,maskBits,(half44x1.extend v58 maskBits [81,88] (by decide +kernel)).lower⟩

def half44x3 : Region geometry :=
  let maskBits : ℕ := 0x1000000000000000000000000000000000000010200000000000400000004
  ⟨⟨12000,-11197,-10529⟩,v155,maskBits,(half44x2.extend v155 maskBits [240] (by decide +kernel)).lower⟩

def half45x0 : Region geometry :=
  let maskBits : ℕ := 0x2000000800000200000002000000000000000000040000000100000000000000000000000
  ⟨⟨-12000,11197,10529⟩,v59,maskBits,(region geometry ⟨-12000,11197,10529⟩ v59 maskBits [92,126,205,237,263,289] (by decide +kernel)).lower⟩

def half46x0 : Region geometry :=
  let maskBits : ℕ := 0x4000080000000000000000000000000000000000000000000000000000000
  ⟨⟨100,-4577,12000⟩,v143,maskBits,(region geometry ⟨100,-4577,12000⟩ v143 maskBits [223,242] (by decide +kernel)).lower⟩

def half50x0 : Region geometry :=
  let maskBits : ℕ := 0x20000008000002000000020000000000000000000000000000000000000000000000000
  ⟨⟨2000,-1613,1263⟩,v125,maskBits,(region geometry ⟨2000,-1613,1263⟩ v125 maskBits [197,229,255,281] (by decide +kernel)).lower⟩

def half51x0 : Region geometry :=
  let maskBits : ℕ := 0x2000000000000000000000
  ⟨⟨-2000,1613,-1263⟩,v56,maskBits,(region geometry ⟨-2000,1613,-1263⟩ v56 maskBits [85] (by decide +kernel)).lower⟩

def half51x1 : Region geometry :=
  let maskBits : ℕ := 0x8000000000000000000000000000000002000000000000000000000
  ⟨⟨-2000,1613,-1263⟩,v141,maskBits,(half51x0.extend v141 maskBits [219] (by decide +kernel)).lower⟩

def half51x2 : Region geometry :=
  let maskBits : ℕ := 0x8000000000000000000000000018000002000000000000000000000
  ⟨⟨-2000,1613,-1263⟩,v74,maskBits,(half51x1.extend v74 maskBits [111,112] (by decide +kernel)).lower⟩

def half52x0 : Region geometry :=
  let maskBits : ℕ := 0x400000004
  ⟨⟨2437,-12000,-2846⟩,v3,maskBits,(region geometry ⟨2437,-12000,-2846⟩ v3 maskBits [2,34] (by decide +kernel)).lower⟩

def half52x1 : Region geometry :=
  let maskBits : ℕ := 0x140000000000000000000000000000000000400000004
  ⟨⟨2437,-12000,-2846⟩,v111,maskBits,(half52x0.extend v111 maskBits [174,176] (by decide +kernel)).lower⟩

def half52x2 : Region geometry :=
  let maskBits : ℕ := 0x200000000140000000000000000000000000000000000400000004
  ⟨⟨2437,-12000,-2846⟩,v137,maskBits,(half52x1.extend v137 maskBits [213] (by decide +kernel)).lower⟩

def half53x0 : Region geometry :=
  let maskBits : ℕ := 0x800002200000000000000000000000000000000000000
  ⟨⟨-2437,12000,2846⟩,v103,maskBits,(region geometry ⟨-2437,12000,2846⟩ v103 maskBits [153,157,179] (by decide +kernel)).lower⟩

def half53x1 : Region geometry :=
  let maskBits : ℕ := 0xa00000000800002200000000000000000000000000000000000000
  ⟨⟨-2437,12000,2846⟩,v136,maskBits,(half53x0.extend v136 maskBits [213,215] (by decide +kernel)).lower⟩

def half53x2 : Region geometry :=
  let maskBits : ℕ := 0xa00000000800002200000000000000000200000000000000000000
  ⟨⟨-2437,12000,2846⟩,v51,maskBits,(half53x1.extend v51 maskBits [81] (by decide +kernel)).lower⟩

def half53x3 : Region geometry :=
  let maskBits : ℕ := 0x2000000000000080a00000000800002200000000000000000200000000000000000000
  ⟨⟨-2437,12000,2846⟩,v143,maskBits,(half53x2.extend v143 maskBits [223,277] (by decide +kernel)).lower⟩

def half53x4 : Region geometry :=
  let maskBits : ℕ := 0x20000000000000a0a00000000800002200000000011000000200000000000000000000
  ⟨⟨-2437,12000,2846⟩,v141,maskBits,(half53x3.extend v141 maskBits [108,112,221] (by decide +kernel)).lower⟩

def half54x0 : Region geometry :=
  let maskBits : ℕ := 0x400000100000040000000400000000000000000100000000400000200000010000000100
  ⟨⟨11699,9872,-12000⟩,v187,maskBits,(region geometry ⟨11699,9872,-12000⟩ v187 maskBits [8,40,69,94,128,202,234,260,286] (by decide +kernel)).lower⟩

def half55x0 : Region geometry :=
  let maskBits : ℕ := 0x100000000000000000000000000000000000000000000000000000
  ⟨⟨-11699,-9872,12000⟩,v136,maskBits,(region geometry ⟨-11699,-9872,12000⟩ v136 maskBits [212] (by decide +kernel)).lower⟩

def half55x1 : Region geometry :=
  let maskBits : ℕ := 0x100000000040000000000000000000000000000000000000000000
  ⟨⟨-11699,-9872,12000⟩,v109,maskBits,(half55x0.extend v109 maskBits [174] (by decide +kernel)).lower⟩

def half57x0 : Region geometry :=
  let maskBits : ℕ := 0x400000000000000000000000000000000000000000000
  ⟨⟨-3673,1284,-12000⟩,v114,maskBits,(region geometry ⟨-3673,1284,-12000⟩ v114 maskBits [178] (by decide +kernel)).lower⟩

def half59x0 : Region geometry :=
  let maskBits : ℕ := 0x800000000000000000000000000000000000000000000000
  ⟨⟨-2375,558,-6000⟩,v120,maskBits,(region geometry ⟨-2375,558,-6000⟩ v120 maskBits [191] (by decide +kernel)).lower⟩

def half61x0 : Region geometry :=
  let maskBits : ℕ := 0x100000000000000000000000000000000000000000000000
  ⟨⟨-11940,3079,-12000⟩,v119,maskBits,(region geometry ⟨-11940,3079,-12000⟩ v119 maskBits [188] (by decide +kernel)).lower⟩

def half62x0 : Region geometry :=
  let maskBits : ℕ := 0x10000004000001000000000000000000000000000000000000000000000000000000000
  ⟨⟨5794,-6000,2391⟩,v146,maskBits,(region geometry ⟨5794,-6000,2391⟩ v146 maskBits [228,254,280] (by decide +kernel)).lower⟩

def half63x0 : Region geometry :=
  let maskBits : ℕ := 0x80000000000000000000000000000000000000000000000
  ⟨⟨-5794,6000,-2391⟩,v117,maskBits,(region geometry ⟨-5794,6000,-2391⟩ v117 maskBits [187] (by decide +kernel)).lower⟩

def half64x0 : Region geometry :=
  let maskBits : ℕ := 0x40000020000001000000000000
  ⟨⟨12000,-4724,6679⟩,v68,maskBits,(region geometry ⟨12000,-4724,6679⟩ v68 maskBits [48,77,102] (by decide +kernel)).lower⟩

def half65x0 : Region geometry :=
  let maskBits : ℕ := 0xc000000000000000000000000018000000000000000000000000000
  ⟨⟨-12000,4724,-6679⟩,v72,maskBits,(region geometry ⟨-12000,4724,-6679⟩ v72 maskBits [111,112,218,219] (by decide +kernel)).lower⟩

def half67x0 : Region geometry :=
  let maskBits : ℕ := 0x40000000000000000000000000000000000
  ⟨⟨-2400,941,-1229⟩,v88,maskBits,(region geometry ⟨-2400,941,-1229⟩ v88 maskBits [138] (by decide +kernel)).lower⟩

def half68x0 : Region geometry :=
  let maskBits : ℕ := 0x2000
  ⟨⟨209,-2400,-519⟩,v9,maskBits,(region geometry ⟨209,-2400,-519⟩ v9 maskBits [13] (by decide +kernel)).lower⟩

def half68x1 : Region geometry :=
  let maskBits : ℕ := 0x1000000000000000000000000040000000000000000000000002000
  ⟨⟨209,-2400,-519⟩,v138,maskBits,(half68x0.extend v138 maskBits [114,216] (by decide +kernel)).lower⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial
