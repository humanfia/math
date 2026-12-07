-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedSurvivorStart/Spatial/Planes0.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial.Edges

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def half0x0 : Region geometry :=
  let maskBits : ℕ := 0x80000800000000000000000000000000000000000000000000000000000000000000000000
  ⟨⟨1,0,0⟩,v191,maskBits,(region geometry ⟨1,0,0⟩ v191 maskBits [275,295] (by decide +kernel)).lower⟩

def half0x1 : Region geometry :=
  let maskBits : ℕ := 0x80000c00000000000000000000000000000000000000000000000000000000000000000000
  ⟨⟨1,0,0⟩,v177,maskBits,(half0x0.extend v177 maskBits [274] (by decide +kernel)).lower⟩

def half0x2 : Region geometry :=
  let maskBits : ℕ := 0x80000c00000000000000000000000000000000000000000000000000000040000000000000
  ⟨⟨1,0,0⟩,v36,maskBits,(half0x1.extend v36 maskBits [54] (by decide +kernel)).lower⟩

def half0x3 : Region geometry :=
  let maskBits : ℕ := 0x80000c00000000000080000000000000000000000000000000000000000040000000000000
  ⟨⟨1,0,0⟩,v144,maskBits,(half0x2.extend v144 maskBits [223] (by decide +kernel)).lower⟩

def half0x4 : Region geometry :=
  let maskBits : ℕ := 0x80000c00000100000080000000000000000000000000000400000400000040000000000000
  ⟨⟨1,0,0⟩,v52,maskBits,(half0x3.extend v52 maskBits [82,106,248] (by decide +kernel)).lower⟩

def half0x5 : Region geometry :=
  let maskBits : ℕ := 0x80000c08000100000080000000000000000000000000000400000400000040000000000000
  ⟨⟨1,0,0⟩,v174,maskBits,(half0x4.extend v174 maskBits [267] (by decide +kernel)).lower⟩

def half0x6 : Region geometry :=
  let maskBits : ℕ := 0x80000c08000100000080020000000000000000000000000400000400000040000000000000
  ⟨⟨1,0,0⟩,v133,maskBits,(half0x5.extend v133 maskBits [209] (by decide +kernel)).lower⟩

def half0x7 : Region geometry :=
  let maskBits : ℕ := 0x80000c08000100000080020000000000000000000002000400000400000040000000000000
  ⟨⟨1,0,0⟩,v80,maskBits,(half0x6.extend v80 maskBits [121] (by decide +kernel)).lower⟩

def half0x8 : Region geometry :=
  let maskBits : ℕ := 0x80000c080001000000c00200000000000000000000020024000004000040e0000000000000
  ⟨⟨1,0,0⟩,v71,maskBits,(half0x7.extend v71 maskBits [53,55,62,109,222] (by decide +kernel)).lower⟩

def half0x9 : Region geometry :=
  let maskBits : ℕ := 0x80000c080001000000c00200000000000000000000020024000004000040e0000100000000
  ⟨⟨1,0,0⟩,v21,maskBits,(half0x8.extend v21 maskBits [32] (by decide +kernel)).lower⟩

def half0x10 : Region geometry :=
  let maskBits : ℕ := 0x80000c080001000000c00200010000000000000000020024000004000040e0000100000000
  ⟨⟨1,0,0⟩,v120,maskBits,(half0x9.extend v120 maskBits [192] (by decide +kernel)).lower⟩

def half0x11 : Region geometry :=
  let maskBits : ℕ := 0x80000c080001000000c00200010000000000040000020024000004000040e0000100100000
  ⟨⟨1,0,0⟩,v93,maskBits,(half0x10.extend v93 maskBits [20,146] (by decide +kernel)).lower⟩

def half0x12 : Region geometry :=
  let maskBits : ℕ := 0x80000c080001000000c00200010000000000040000020024000004000040e0000100100004
  ⟨⟨1,0,0⟩,v3,maskBits,(half0x11.extend v3 maskBits [2] (by decide +kernel)).lower⟩

def half0x13 : Region geometry :=
  let maskBits : ℕ := 0x80000c080001000000c00200010000000000040000020024000004000140e0000500100004
  ⟨⟨1,0,0⟩,v23,maskBits,(half0x12.extend v23 maskBits [34,64] (by decide +kernel)).lower⟩

def half0x14 : Region geometry :=
  let maskBits : ℕ := 0x80000c080001000000c00200010000000000040000020024000104000140e0000500100004
  ⟨⟨1,0,0⟩,v58,maskBits,(half0x13.extend v58 maskBits [88] (by decide +kernel)).lower⟩

def half0x15 : Region geometry :=
  let maskBits : ℕ := 0x98000c0c0001010000c00300010000000000040000060024000104000140e0000500100004
  ⟨⟨1,0,0⟩,v190,maskBits,(half0x14.extend v190 maskBits [122,208,240,266,291,292] (by decide +kernel)).lower⟩

def half0x16 : Region geometry :=
  let maskBits : ℕ := 0x98001c0e0009018000c00300010000000000040000060024000104000140e0000500100004
  ⟨⟨1,0,0⟩,v162,maskBits,(half0x15.extend v162 maskBits [239,251,265,276] (by decide +kernel)).lower⟩

def half0x17 : Region geometry :=
  let maskBits : ℕ := 0x98001c0e0009018001c00380010000000000040000060024000104000140e0000500100004
  ⟨⟨1,0,0⟩,v145,maskBits,(half0x16.extend v145 maskBits [207,224] (by decide +kernel)).lower⟩

def half0x18 : Region geometry :=
  let maskBits : ℕ := 0x98001c0e0009018001c00380050000000000040000060024000104000140e0000500100004
  ⟨⟨1,0,0⟩,v122,maskBits,(half0x17.extend v122 maskBits [194] (by decide +kernel)).lower⟩

def half0x19 : Region geometry :=
  let maskBits : ℕ := 0x98001c0e0009018001c003800500000000000420000e0024000104000140e0000500100004
  ⟨⟨1,0,0⟩,v91,maskBits,(half0x18.extend v91 maskBits [123,141] (by decide +kernel)).lower⟩

def half0x20 : Region geometry :=
  let maskBits : ℕ := 0x98001c0e0009018001c003800500000000000420000e0026000304000140e0000500100004
  ⟨⟨1,0,0⟩,v68,maskBits,(half0x19.extend v68 maskBits [89,105] (by decide +kernel)).lower⟩

def half0x21 : Region geometry :=
  let maskBits : ℕ := 0x98001c0e0009018001c003800500000000000420000e00260003060003c0e0000500100004
  ⟨⟨1,0,0⟩,v51,maskBits,(half0x20.extend v51 maskBits [63,65,81] (by decide +kernel)).lower⟩

def half0x22 : Region geometry :=
  let maskBits : ℕ := 0x98001c0e0009018001c003800500000000000420000e00260003060003c0e8000d00100004
  ⟨⟨1,0,0⟩,v33,maskBits,(half0x21.extend v33 maskBits [35,51] (by decide +kernel)).lower⟩

def half0x23 : Region geometry :=
  let maskBits : ℕ := 0x98001c0e0009018001c003800500000000000420000e00260003060003c0f8000d00140004
  ⟨⟨1,0,0⟩,v13,maskBits,(half0x22.extend v13 maskBits [18,52] (by decide +kernel)).lower⟩

def half0x24 : Region geometry :=
  let maskBits : ℕ := 0x98003c0e0029018003c003800500000000000420000e00260003060003c0f8000d00140004
  ⟨⟨1,0,0⟩,v181,maskBits,(half0x23.extend v181 maskBits [225,253,277] (by decide +kernel)).lower⟩

def half0x25 : Region geometry :=
  let maskBits : ℕ := 0x9a003c0e802901a003c003a00d80000000000420000e00260003060003c0f8000d00140004
  ⟨⟨1,0,0⟩,v188,maskBits,(half0x24.extend v188 maskBits [191,195,205,237,263,289] (by decide +kernel)).lower⟩

def half0x26 : Region geometry :=
  let maskBits : ℕ := 0x9a003c0e802901a003c003a00d80000100000420000e00260003060003c0f8000d00140004
  ⟨⟨1,0,0⟩,v108,maskBits,(half0x25.extend v108 maskBits [168] (by decide +kernel)).lower⟩

def half0x27 : Region geometry :=
  let maskBits : ℕ := 0x9a003c0e802901a003c003a00d80000180000420000e00260003060003c0f8000d00140004
  ⟨⟨1,0,0⟩,v106,maskBits,(half0x26.extend v106 maskBits [167] (by decide +kernel)).lower⟩

def half0x28 : Region geometry :=
  let maskBits : ℕ := 0x9b003c0ec02901f003c00ff00d800001c0000c3000ef0027003b07001fc0fc00ed01160024
  ⟨⟨1,0,0⟩,v135,maskBits,(half0x27.extend v135 maskBits [5,17,24,37,38,39,50,66,67,68,80,91,92,93,104,120,125,126,127,140,147,166,204,206,210,211,236,238,262,288] (by decide +kernel)).lower⟩

def half0x29 : Region geometry :=
  let maskBits : ℕ := 0x9b013c0ec06905f013c00ff01d800001c0000c3000ef0027003b47001fc0fc00ed01170024
  ⟨⟨1,0,0⟩,v157,maskBits,(half0x28.extend v157 maskBits [16,86,196,228,242,254,280] (by decide +kernel)).lower⟩

def half0x30 : Region geometry :=
  let maskBits : ℕ := 0x9b013c0ec06905f013c00ff01d800005e0000c3800ef0027003b47001fc0fc00ed01170024
  ⟨⟨1,0,0⟩,v109,maskBits,(half0x29.extend v109 maskBits [139,165,170] (by decide +kernel)).lower⟩

def half0x31 : Region geometry :=
  let maskBits : ℕ := 0x9b013c2ec06925f013d00ff01d800007e0000c3800ef0037003b4f001fd2fc00ed01170024
  ⟨⟨1,0,0⟩,v159,maskBits,(half0x30.extend v159 maskBits [57,60,83,108,169,220,245,269] (by decide +kernel)).lower⟩

def half0x32 : Region geometry :=
  let maskBits : ℕ := 0x9b013c2ec0693df013d00ff01d900007e0001c3800ef0077803b7f801fdafe00ed01170024
  ⟨⟨1,0,0⟩,v158,maskBits,(half0x31.extend v158 maskBits [49,59,79,84,85,103,110,148,188,243,244] (by decide +kernel)).lower⟩

def half0x33 : Region geometry :=
  let maskBits : ℕ := 0x9b013c2ec0693df013d00ff01d980007e0001c3800ef0077803b7f801fdafe00ed01170024
  ⟨⟨1,0,0⟩,v117,maskBits,(half0x32.extend v117 maskBits [187] (by decide +kernel)).lower⟩

def half0x34 : Region geometry :=
  let maskBits : ℕ := 0x9b013ceec0693df013d00ff01d980007e0003c3800ef0077803b7f801fdafe00ed01170024
  ⟨⟨1,0,0⟩,v176,maskBits,(half0x33.extend v176 maskBits [149,270,271] (by decide +kernel)).lower⟩

def half0x35 : Region geometry :=
  let maskBits : ℕ := 0x9b013ceec0693df013d00ff01d980007e0003c3800ef8077803b7f801fdafe00ed01170024
  ⟨⟨1,0,0⟩,v77,maskBits,(half0x34.extend v77 maskBits [119] (by decide +kernel)).lower⟩

def half0x36 : Region geometry :=
  let maskBits : ℕ := 0x9b013ceec0693df013d01ff01d980007e0003c3800efc077803b7f801fdffe00ed83178024
  ⟨⟨1,0,0⟩,v136,maskBits,(half0x35.extend v136 maskBits [15,25,31,56,58,118,212] (by decide +kernel)).lower⟩

def half0x37 : Region geometry :=
  let maskBits : ℕ := 0x9b413ceed0693df413d01ff81d980007e0003c3801efc077807b7f803fdffe01ed83178124
  ⟨⟨1,0,0⟩,v186,maskBits,(half0x36.extend v186 maskBits [8,40,69,94,128,203,234,260,286] (by decide +kernel)).lower⟩

def half0x38 : Region geometry :=
  let maskBits : ℕ := 0x9b413ceed0693df413d81ffc1d980007e0003c3801efc077807b7f803fdffe01ed83178124
  ⟨⟨1,0,0⟩,v140,maskBits,(half0x37.extend v140 maskBits [202,219] (by decide +kernel)).lower⟩

def half0x39 : Region geometry :=
  let maskBits : ℕ := 0x9b413efff0693dfc13f81ffc1d980007f0003c3801efc077807b7f803fdffe01eda31f8124
  ⟨⟨1,0,0⟩,v18,maskBits,(half0x38.extend v18 maskBits [19,29,164,221,235,261,264,268,273] (by decide +kernel)).lower⟩

def half0x40 : Region geometry :=
  let maskBits : ℕ := 0x9b433efff0e93dfc33f81ffc3d98200ff2003c3809efc077c27b7fa13fdfff09eda39f8124
  ⟨⟨1,0,0⟩,v116,maskBits,(half0x39.extend v116 maskBits [23,43,48,72,77,97,102,131,161,171,181,197,229,255,281] (by decide +kernel)).lower⟩

def half0x41 : Region geometry :=
  let maskBits : ℕ := 0x9b433efff0e93dfc33fc3ffc3d98208ff2003c3c09efc177c27b7fa13fdfff09eda39f8124
  ⟨⟨1,0,0⟩,v111,maskBits,(half0x40.extend v111 maskBits [112,138,175,213,218] (by decide +kernel)).lower⟩

def half0x42 : Region geometry :=
  let maskBits : ℕ := 0x9b433efff0e93dfc33fc3ffc3d98218ff3003c3c09efc177c27b7fa13fdfff09eda39f8124
  ⟨⟨1,0,0⟩,v112,maskBits,(half0x41.extend v112 maskBits [160,176] (by decide +kernel)).lower⟩

def half1x0 : Region geometry :=
  let maskBits : ℕ := 0x800000200000000000000000000000000000000000000
  ⟨⟨-1,0,0⟩,v98,maskBits,(region geometry ⟨-1,0,0⟩ v98 maskBits [153,179] (by decide +kernel)).lower⟩

def half1x1 : Region geometry :=
  let maskBits : ℕ := 0x100000040000010000000100000800000200000000000000000000000000000000000000
  ⟨⟨-1,0,0⟩,v185,maskBits,(half1x0.extend v185 maskBits [200,232,258,284] (by decide +kernel)).lower⟩

def half1x2 : Region geometry :=
  let maskBits : ℕ := 0x100000040000010000000100000c00000200000000000000000000000000000000000000
  ⟨⟨-1,0,0⟩,v113,maskBits,(half1x1.extend v113 maskBits [178] (by decide +kernel)).lower⟩

def half1x3 : Region geometry :=
  let maskBits : ℕ := 0x100000040000010000000100000e00000200000000000000000000000000000000000000
  ⟨⟨-1,0,0⟩,v112,maskBits,(half1x2.extend v112 maskBits [177] (by decide +kernel)).lower⟩

def half1x4 : Region geometry :=
  let maskBits : ℕ := 0x100000040000010000000100000f0000c600001000000000000000000000000000000000
  ⟨⟨-1,0,0⟩,v111,maskBits,(half1x3.extend v111 maskBits [132,154,158,159,176] (by decide +kernel)).lower⟩

def half1x5 : Region geometry :=
  let maskBits : ℕ := 0x100000040000010001800100000f0000c600001000040000000000000000000000000000
  ⟨⟨-1,0,0⟩,v137,maskBits,(half1x4.extend v137 maskBits [114,215,216] (by decide +kernel)).lower⟩

def half1x6 : Region geometry :=
  let maskBits : ℕ := 0x100000040000010001800100000f0000c700001000040000000000000000000000000000
  ⟨⟨-1,0,0⟩,v97,maskBits,(half1x5.extend v97 maskBits [152] (by decide +kernel)).lower⟩

def half1x7 : Region geometry :=
  let maskBits : ℕ := 0x100000040000010001800100001f0000c7800010000c0004000002000000000000000000
  ⟨⟨-1,0,0⟩,v116,maskBits,(half1x6.extend v116 maskBits [73,98,115,151,180] (by decide +kernel)).lower⟩

def half1x8 : Region geometry :=
  let maskBits : ℕ := 0x140000050000014001800140001f0000c7800430000c000c000006000000300000000000
  ⟨⟨-1,0,0⟩,v183,maskBits,(half1x7.extend v183 maskBits [44,45,74,99,133,138,198,230,256,282] (by decide +kernel)).lower⟩

def half1x9 : Region geometry :=
  let maskBits : ℕ := 0x140000050000014001800140001f8000c7800430000c000c000006000000300000000000
  ⟨⟨-1,0,0⟩,v110,maskBits,(half1x8.extend v110 maskBits [175] (by decide +kernel)).lower⟩

def half1x10 : Region geometry :=
  let maskBits : ℕ := 0x1c000007000001c0078001c0041f8000e7800430000c000c000006000000300000000000
  ⟨⟨-1,0,0⟩,v140,maskBits,(half1x9.extend v140 maskBits [157,186,199,217,218,231,257,283] (by decide +kernel)).lower⟩

def half1x11 : Region geometry :=
  let maskBits : ℕ := 0x3c00000f000003c007a003c0041f8001e7800432000c000e000007000000380000000400
  ⟨⟨-1,0,0⟩,v136,maskBits,(half1x10.extend v136 maskBits [10,43,72,97,129,160,201,213,233,259,285] (by decide +kernel)).lower⟩

def half1x12 : Region geometry :=
  let maskBits : ℕ := 0x3c00000f000003c007e003c0041f8001e780043a003e000e8000074000003a0008000400
  ⟨⟨-1,0,0⟩,v77,maskBits,(half1x11.extend v77 maskBits [27,41,70,95,113,116,117,131,214] (by decide +kernel)).lower⟩

def half1x13 : Region geometry :=
  let maskBits : ℕ := 0x3c00000f000003c007e003c00c3f8001e7c0043a003e000e8000074000003a0008000400
  ⟨⟨-1,0,0⟩,v118,maskBits,(half1x12.extend v118 maskBits [150,181,187] (by decide +kernel)).lower⟩

def half1x14 : Region geometry :=
  let maskBits : ℕ := 0x3c00000f009003c007e003c00c3f8001e7e0043a003e000e8010074000003a0008000400
  ⟨⟨-1,0,0⟩,v54,maskBits,(half1x13.extend v54 maskBits [84,149,244,247] (by decide +kernel)).lower⟩

def half1x15 : Region geometry :=
  let maskBits : ℕ := 0x3c00400f009003c007e003c00c3f8001e7e0043a003e000e8010074000003a0008000400
  ⟨⟨-1,0,0⟩,v175,maskBits,(half1x14.extend v175 maskBits [270] (by decide +kernel)).lower⟩

def half1x16 : Region geometry :=
  let maskBits : ℕ := 0x3c00400f009003c00fe003c00c3f8001e7e0043a003e000e8010074000003a0008000400
  ⟨⟨-1,0,0⟩,v141,maskBits,(half1x15.extend v141 maskBits [219] (by decide +kernel)).lower⟩

def half1x17 : Region geometry :=
  let maskBits : ℕ := 0x3c00400f009003c00fe003c00c3f8001e7e0043a003f000e8010074000003a0008000400
  ⟨⟨-1,0,0⟩,v72,maskBits,(half1x16.extend v72 maskBits [112] (by decide +kernel)).lower⟩

def half1x18 : Region geometry :=
  let maskBits : ℕ := 0x3c00400f009003c00fe003c00c3fc001e7e0043a003f000e8010074000003a0008000400
  ⟨⟨-1,0,0⟩,v109,maskBits,(half1x17.extend v109 maskBits [174] (by decide +kernel)).lower⟩

def half1x19 : Region geometry :=
  let maskBits : ℕ := 0x3c00400f009803c00fe003c00c3fc001e7e0043a003f000e8010074000003a0008000400
  ⟨⟨-1,0,0⟩,v157,maskBits,(half1x18.extend v157 maskBits [243] (by decide +kernel)).lower⟩

def half1x20 : Region geometry :=
  let maskBits : ℕ := 0x3c00400f009803c00fe003c00c3fc803e7e0043a003f800e8030074004003a004c000400
  ⟨⟨-1,0,0⟩,v56,maskBits,(half1x19.extend v56 maskBits [26,30,58,85,111,161,171] (by decide +kernel)).lower⟩

def half1x21 : Region geometry :=
  let maskBits : ℕ := 0x3e00400f809803e00fe003c00c3fc803e7e0043a003f800e8030074004003a004c002400
  ⟨⟨-1,0,0⟩,v182,maskBits,(half1x20.extend v182 maskBits [13,229,255,281] (by decide +kernel)).lower⟩

def half1x22 : Region geometry :=
  let maskBits : ℕ := 0x3e00400f809803e00ff003e00c3fc803e7e0047a007f801e80300f4004007a004c007e00
  ⟨⟨-1,0,0⟩,v78,maskBits,(half1x21.extend v78 maskBits [9,11,12,14,46,75,100,118,134,197,212] (by decide +kernel)).lower⟩

def half1x23 : Region geometry :=
  let maskBits : ℕ := 0x7e00401f809807e00ff007e00c3fcff3e7e0047b007f801ec0300f6004007b004c007f00
  ⟨⟨-1,0,0⟩,v107,maskBits,(half1x22.extend v107 maskBits [8,40,69,94,128,164,165,166,167,168,169,170,202,234,260,286] (by decide +kernel)).lower⟩

def half1x24 : Region geometry :=
  let maskBits : ℕ := 0x17e00405f80981fe00ff01fe01c3fcff3e7e0047b007f801ec0300f6004007b004c007f00
  ⟨⟨-1,0,0⟩,v119,maskBits,(half1x23.extend v119 maskBits [188,203,204,235,236,262,288] (by decide +kernel)).lower⟩

def half1x25 : Region geometry :=
  let maskBits : ℕ := 0x17e00405f80981fe00ff01fe01c3fcff3e7f0047b807f801ee0300f7004007b804c007f00
  ⟨⟨-1,0,0⟩,v94,maskBits,(half1x24.extend v94 maskBits [39,68,93,127,148] (by decide +kernel)).lower⟩

def half1x26 : Region geometry :=
  let maskBits : ℕ := 0x17f00405fc0981ff00ff01ff01c7fcff3e7f0047b807f801ee0300f7004007b804c097f00
  ⟨⟨-1,0,0⟩,v13,maskBits,(half1x25.extend v13 maskBits [16,19,182,196,228,254,280] (by decide +kernel)).lower⟩

def half1x27 : Region geometry :=
  let maskBits : ℕ := 0x17f00405fc0981ff00ff01ff01c7fcff3e7f0047b807f805ee0302f7004017b804c097f00
  ⟨⟨-1,0,0⟩,v68,maskBits,(half1x26.extend v68 maskBits [48,77,102] (by decide +kernel)).lower⟩

def half1x28 : Region geometry :=
  let maskBits : ℕ := 0x5ffa0417fe09a5ffa0ff05ff81c7fcff3e7f01c7ba07f81dee8b1af7004017b804c097f00
  ⟨⟨-1,0,0⟩,v58,maskBits,(half1x27.extend v58 maskBits [79,80,87,91,103,104,125,139,140,195,206,225,227,238,241,253,261,264,277,279,287,290] (by decide +kernel)).lower⟩

def half1x29 : Region geometry :=
  let maskBits : ℕ := 0x5ffa0417fe09a5ffa0ff05ff81c7fcff3e7f01c7ba07f81dee8b1af7004017ba04c097f00
  ⟨⟨-1,0,0⟩,v23,maskBits,(half1x28.extend v23 maskBits [37] (by decide +kernel)).lower⟩

def half1x30 : Region geometry :=
  let maskBits : ℕ := 0xfffa043ffe09afffa0ff0fff89c7fcff3e7f81c7be87f81defab1af7e04077be8ee0bffe8
  ⟨⟨-1,0,0⟩,v21,maskBits,(half1x29.extend v21 maskBits [3,5,6,7,15,17,25,29,31,35,38,49,50,65,66,67,89,92,123,126,147,191,205,207,237,239,263,265,289,291] (by decide +kernel)).lower⟩

def half1x31 : Region geometry :=
  let maskBits : ℕ := 0xfffa06fffe9bffffbdffbfffd9c7fcff3e7fc3c7bef7fe7defbffaf7ecc077be8ee0bffe8
  ⟨⟨-1,0,0⟩,v143,maskBits,(half1x30.extend v143 maskBits [59,62,63,81,82,83,86,88,105,106,109,110,120,121,122,141,146,192,194,208,209,211,220,222,223,224,240,242,245,248,251,266,267,269] (by decide +kernel)).lower⟩

def half1x32 : Region geometry :=
  let maskBits : ℕ := 0xfffa0efffe9bffffbdffbfffd9c7fcff3e7fc3c7bef7fe7defbffaf7ecd0f7bedee0bffe8
  ⟨⟨-1,0,0⟩,v34,maskBits,(half1x31.extend v34 maskBits [32,34,51,56,271] (by decide +kernel)).lower⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial
