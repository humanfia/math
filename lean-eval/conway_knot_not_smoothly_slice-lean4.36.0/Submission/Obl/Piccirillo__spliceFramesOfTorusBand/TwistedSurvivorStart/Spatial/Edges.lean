-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedSurvivorStart/Spatial/Edges.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.States
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.FastPickup.Data
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Table

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private def edges7x0 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v0,v1)) (.entry (v165,v166))) (.entry (v84,v85)))

private def edges7x1 : Table (Vertex × Vertex) := (.branch (.entry (v40,v42)) (.entry (v120,v121)))

private def edges7x2 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v21,v22)) (.entry (v187,v188))) (.entry (v102,v103)))

private def edges7x3 : Table (Vertex × Vertex) := (.branch (.entry (v62,v64)) (.entry (v144,v145)))

private def edges7x4 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v11,v13)) (.entry (v176,v178))) (.entry (v91,v95)))

private def edges7x5 : Table (Vertex × Vertex) := (.branch (.entry (v50,v51)) (.entry (v132,v133)))

private def edges7x6 : Table (Vertex × Vertex) := (.branch (.entry (v30,v33)) (.entry (v111,v112)))

private def edges7x7 : Table (Vertex × Vertex) := (.branch (.entry (v72,v74)) (.entry (v155,v156)))

private def edges7x8 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v6,v7)) (.entry (v170,v172))) (.entry (v88,v91)))

private def edges7x9 : Table (Vertex × Vertex) := (.branch (.entry (v45,v48)) (.entry (v126,v127)))

private def edges7x10 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v26,v27)) (.entry (v191,v3))) (.entry (v107,v108)))

private def edges7x11 : Table (Vertex × Vertex) := (.branch (.entry (v67,v68)) (.entry (v149,v150)))

private def edges7x12 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v15,v16)) (.entry (v181,v182))) (.entry (v97,v99)))

private def edges7x13 : Table (Vertex × Vertex) := (.branch (.entry (v57,v58)) (.entry (v138,v139)))

private def edges7x14 : Table (Vertex × Vertex) := (.branch (.entry (v36,v37)) (.entry (v116,v123)))

private def edges7x15 : Table (Vertex × Vertex) := (.branch (.entry (v78,v79)) (.entry (v160,v161)))

private def edges3x0 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x0 edges7x1) (.branch edges7x2 edges7x3)) (.branch (.branch edges7x4 edges7x5) (.branch edges7x6 edges7x7))) (.branch (.branch (.branch edges7x8 edges7x9) (.branch edges7x10 edges7x11)) (.branch (.branch edges7x12 edges7x13) (.branch edges7x14 edges7x15))))

private def edges7x16 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v3,v5)) (.entry (v168,v169))) (.entry (v86,v87)))

private def edges7x17 : Table (Vertex × Vertex) := (.branch (.entry (v43,v44)) (.entry (v123,v124)))

private def edges7x18 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v23,v25)) (.entry (v190,v191))) (.entry (v103,v107)))

private def edges7x19 : Table (Vertex × Vertex) := (.branch (.entry (v65,v66)) (.entry (v146,v147)))

private def edges7x20 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v14,v15)) (.entry (v179,v180))) (.entry (v94,v95)))

private def edges7x21 : Table (Vertex × Vertex) := (.branch (.entry (v54,v55)) (.entry (v135,v136)))

private def edges7x22 : Table (Vertex × Vertex) := (.branch (.entry (v33,v36)) (.entry (v115,v116)))

private def edges7x23 : Table (Vertex × Vertex) := (.branch (.entry (v75,v77)) (.entry (v158,v159)))

private def edges7x24 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v9,v10)) (.entry (v173,v175))) (.entry (v90,v91)))

private def edges7x25 : Table (Vertex × Vertex) := (.branch (.entry (v48,v50)) (.entry (v129,v130)))

private def edges7x26 : Table (Vertex × Vertex) := (.branch (.entry (v28,v29)) (.entry (v109,v111)))

private def edges7x27 : Table (Vertex × Vertex) := (.branch (.entry (v69,v72)) (.entry (v152,v153)))

private def edges7x28 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v18,v20)) (.entry (v184,v185))) (.entry (v99,v102)))

private def edges7x29 : Table (Vertex × Vertex) := (.branch (.entry (v59,v60)) (.entry (v141,v142)))

private def edges7x30 : Table (Vertex × Vertex) := (.branch (.entry (v38,v40)) (.entry (v118,v119)))

private def edges7x31 : Table (Vertex × Vertex) := (.branch (.entry (v81,v83)) (.entry (v161,v163)))

private def edges3x1 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x16 edges7x17) (.branch edges7x18 edges7x19)) (.branch (.branch edges7x20 edges7x21) (.branch edges7x22 edges7x23))) (.branch (.branch (.branch edges7x24 edges7x25) (.branch edges7x26 edges7x27)) (.branch (.branch edges7x28 edges7x29) (.branch edges7x30 edges7x31))))

private def edges7x32 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v2,v3)) (.entry (v166,v167))) (.entry (v85,v87)))

private def edges7x33 : Table (Vertex × Vertex) := (.branch (.entry (v42,v43)) (.entry (v121,v122)))

private def edges7x34 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v22,v23)) (.entry (v188,v190))) (.entry (v103,v105)))

private def edges7x35 : Table (Vertex × Vertex) := (.branch (.entry (v63,v64)) (.entry (v145,v147)))

private def edges7x36 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v13,v14)) (.entry (v177,v178))) (.entry (v92,v93)))

private def edges7x37 : Table (Vertex × Vertex) := (.branch (.entry (v52,v53)) (.entry (v133,v135)))

private def edges7x38 : Table (Vertex × Vertex) := (.branch (.entry (v32,v33)) (.entry (v113,v114)))

private def edges7x39 : Table (Vertex × Vertex) := (.branch (.entry (v74,v75)) (.entry (v156,v157)))

private def edges7x40 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v7,v9)) (.entry (v172,v173))) (.entry (v88,v97)))

private def edges7x41 : Table (Vertex × Vertex) := (.branch (.entry (v47,v48)) (.entry (v128,v129)))

private def edges7x42 : Table (Vertex × Vertex) := (.branch (.entry (v27,v29)) (.entry (v108,v109)))

private def edges7x43 : Table (Vertex × Vertex) := (.branch (.entry (v69,v70)) (.entry (v151,v152)))

private def edges7x44 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v17,v18)) (.entry (v183,v184))) (.entry (v99,v100)))

private def edges7x45 : Table (Vertex × Vertex) := (.branch (.entry (v58,v60)) (.entry (v139,v140)))

private def edges7x46 : Table (Vertex × Vertex) := (.branch (.entry (v37,v38)) (.entry (v116,v125)))

private def edges7x47 : Table (Vertex × Vertex) := (.branch (.entry (v80,v81)) (.entry (v160,v164)))

private def edges3x2 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x32 edges7x33) (.branch edges7x34 edges7x35)) (.branch (.branch edges7x36 edges7x37) (.branch edges7x38 edges7x39))) (.branch (.branch (.branch edges7x40 edges7x41) (.branch edges7x42 edges7x43)) (.branch (.branch edges7x44 edges7x45) (.branch edges7x46 edges7x47))))

private def edges7x48 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v4,v5)) (.entry (v169,v170))) (.entry (v88,v89)))

private def edges7x49 : Table (Vertex × Vertex) := (.branch (.entry (v45,v46)) (.entry (v125,v126)))

private def edges7x50 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v24,v25)) (.entry (v191,v1))) (.entry (v105,v106)))

private def edges7x51 : Table (Vertex × Vertex) := (.branch (.entry (v65,v68)) (.entry (v148,v149)))

private def edges7x52 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v14,v17)) (.entry (v180,v182))) (.entry (v96,v97)))

private def edges7x53 : Table (Vertex × Vertex) := (.branch (.entry (v56,v57)) (.entry (v136,v138)))

private def edges7x54 : Table (Vertex × Vertex) := (.branch (.entry (v34,v36)) (.entry (v116,v118)))

private def edges7x55 : Table (Vertex × Vertex) := (.branch (.entry (v77,v78)) (.entry (v159,v164)))

private def edges7x56 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v10,v11)) (.entry (v175,v176))) (.entry (v91,v93)))

private def edges7x57 : Table (Vertex × Vertex) := (.branch (.entry (v48,v52)) (.entry (v130,v132)))

private def edges7x58 : Table (Vertex × Vertex) := (.branch (.entry (v30,v31)) (.entry (v109,v113)))

private def edges7x59 : Table (Vertex × Vertex) := (.branch (.entry (v71,v72)) (.entry (v153,v155)))

private def edges7x60 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v19,v20)) (.entry (v186,v187))) (.entry (v100,v101)))

private def edges7x61 : Table (Vertex × Vertex) := (.branch (.entry (v61,v62)) (.entry (v142,v143)))

private def edges7x62 : Table (Vertex × Vertex) := (.branch (.entry (v39,v40)) (.entry (v118,v122)))

private def edges7x63 : Table (Vertex × Vertex) := (.branch (.entry (v82,v83)) (.entry (v163,v164)))

private def edges3x3 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x48 edges7x49) (.branch edges7x50 edges7x51)) (.branch (.branch edges7x52 edges7x53) (.branch edges7x54 edges7x55))) (.branch (.branch (.branch edges7x56 edges7x57) (.branch edges7x58 edges7x59)) (.branch (.branch edges7x60 edges7x61) (.branch edges7x62 edges7x63))))

private def edges7x64 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v1,v2)) (.entry (v165,v167))) (.entry (v85,v86)))

private def edges7x65 : Table (Vertex × Vertex) := (.branch (.entry (v41,v42)) (.entry (v120,v122)))

private def edges7x66 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v21,v23)) (.entry (v188,v189))) (.entry (v103,v104)))

private def edges7x67 : Table (Vertex × Vertex) := (.branch (.entry (v62,v65)) (.entry (v145,v146)))

private def edges7x68 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v12,v13)) (.entry (v176,v179))) (.entry (v91,v96)))

private def edges7x69 : Table (Vertex × Vertex) := (.branch (.entry (v51,v52)) (.entry (v133,v134)))

private def edges7x70 : Table (Vertex × Vertex) := (.branch (.entry (v31,v32)) (.entry (v112,v113)))

private def edges7x71 : Table (Vertex × Vertex) := (.branch (.entry (v73,v74)) (.entry (v155,v157)))

private def edges7x72 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v7,v8)) (.entry (v171,v172))) (.entry (v88,v96)))

private def edges7x73 : Table (Vertex × Vertex) := (.branch (.entry (v46,v47)) (.entry (v127,v128)))

private def edges7x74 : Table (Vertex × Vertex) := (.branch (.entry (v27,v28)) (.entry (v107,v109)))

private def edges7x75 : Table (Vertex × Vertex) := (.branch (.entry (v68,v69)) (.entry (v150,v151)))

private def edges7x76 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v16,v17)) (.entry (v182,v183))) (.entry (v98,v99)))

private def edges7x77 : Table (Vertex × Vertex) := (.branch (.entry (v58,v59)) (.entry (v138,v140)))

private def edges7x78 : Table (Vertex × Vertex) := (.branch (.entry (v36,v38)) (.entry (v116,v124)))

private def edges7x79 : Table (Vertex × Vertex) := (.branch (.entry (v79,v80)) (.entry (v160,v163)))

private def edges3x4 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x64 edges7x65) (.branch edges7x66 edges7x67)) (.branch (.branch edges7x68 edges7x69) (.branch edges7x70 edges7x71))) (.branch (.branch (.branch edges7x72 edges7x73) (.branch edges7x74 edges7x75)) (.branch (.branch edges7x76 edges7x77) (.branch edges7x78 edges7x79))))

private def edges7x80 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v3,v6)) (.entry (v168,v170))) (.entry (v87,v88)))

private def edges7x81 : Table (Vertex × Vertex) := (.branch (.entry (v44,v45)) (.entry (v124,v125)))

private def edges7x82 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v23,v26)) (.entry (v191,v0))) (.entry (v104,v105)))

private def edges7x83 : Table (Vertex × Vertex) := (.branch (.entry (v65,v67)) (.entry (v147,v148)))

private def edges7x84 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v14,v16)) (.entry (v180,v181))) (.entry (v95,v96)))

private def edges7x85 : Table (Vertex × Vertex) := (.branch (.entry (v55,v56)) (.entry (v136,v137)))

private def edges7x86 : Table (Vertex × Vertex) := (.branch (.entry (v34,v35)) (.entry (v116,v117)))

private def edges7x87 : Table (Vertex × Vertex) := (.branch (.entry (v76,v77)) (.entry (v159,v160)))

private def edges7x88 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v9,v11)) (.entry (v174,v175))) (.entry (v91,v92)))

private def edges7x89 : Table (Vertex × Vertex) := (.branch (.entry (v48,v51)) (.entry (v130,v131)))

private def edges7x90 : Table (Vertex × Vertex) := (.branch (.entry (v29,v30)) (.entry (v109,v112)))

private def edges7x91 : Table (Vertex × Vertex) := (.branch (.entry (v70,v71)) (.entry (v153,v154)))

private def edges7x92 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v18,v21)) (.entry (v185,v186))) (.entry (v99,v103)))

private def edges7x93 : Table (Vertex × Vertex) := (.branch (.entry (v60,v61)) (.entry (v141,v143)))

private def edges7x94 : Table (Vertex × Vertex) := (.branch (.entry (v38,v42)) (.entry (v118,v120)))

private def edges7x95 : Table (Vertex × Vertex) := (.branch (.entry (v81,v84)) (.entry (v162,v163)))

private def edges3x5 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x80 edges7x81) (.branch edges7x82 edges7x83)) (.branch (.branch edges7x84 edges7x85) (.branch edges7x86 edges7x87))) (.branch (.branch (.branch edges7x88 edges7x89) (.branch edges7x90 edges7x91)) (.branch (.branch edges7x92 edges7x93) (.branch edges7x94 edges7x95))))

private def edges7x96 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v3,v4)) (.entry (v167,v168))) (.entry (v85,v88)))

private def edges7x97 : Table (Vertex × Vertex) := (.branch (.entry (v42,v44)) (.entry (v122,v123)))

private def edges7x98 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v23,v24)) (.entry (v189,v190))) (.entry (v103,v106)))

private def edges7x99 : Table (Vertex × Vertex) := (.branch (.entry (v64,v65)) (.entry (v145,v148)))

private def edges7x100 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v13,v18)) (.entry (v178,v179))) (.entry (v93,v94)))

private def edges7x101 : Table (Vertex × Vertex) := (.branch (.entry (v53,v54)) (.entry (v134,v135)))

private def edges7x102 : Table (Vertex × Vertex) := (.branch (.entry (v33,v34)) (.entry (v114,v115)))

private def edges7x103 : Table (Vertex × Vertex) := (.branch (.entry (v75,v76)) (.entry (v157,v158)))

private def edges7x104 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v8,v9)) (.entry (v173,v174))) (.entry (v89,v90)))

private def edges7x105 : Table (Vertex × Vertex) := (.branch (.entry (v48,v49)) (.entry (v128,v130)))

private def edges7x106 : Table (Vertex × Vertex) := (.branch (.entry (v27,v30)) (.entry (v109,v110)))

private def edges7x107 : Table (Vertex × Vertex) := (.branch (.entry (v69,v71)) (.entry (v151,v153)))

private def edges7x108 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v18,v19)) (.entry (v183,v185))) (.entry (v99,v101)))

private def edges7x109 : Table (Vertex × Vertex) := (.branch (.entry (v58,v61)) (.entry (v140,v141)))

private def edges7x110 : Table (Vertex × Vertex) := (.branch (.entry (v38,v39)) (.entry (v117,v118)))

private def edges7x111 : Table (Vertex × Vertex) := (.branch (.entry (v81,v82)) (.entry (v161,v162)))

private def edges3x6 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x96 edges7x97) (.branch edges7x98 edges7x99)) (.branch (.branch edges7x100 edges7x101) (.branch edges7x102 edges7x103))) (.branch (.branch (.branch edges7x104 edges7x105) (.branch edges7x106 edges7x107)) (.branch (.branch edges7x108 edges7x109) (.branch edges7x110 edges7x111))))

private def edges7x112 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v5,v6)) (.entry (v170,v171))) (.entry (v88,v90)))

private def edges7x113 : Table (Vertex × Vertex) := (.branch (.entry (v45,v47)) (.entry (v125,v127)))

private def edges7x114 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v25,v26)) (.entry (v191,v2))) (.entry (v106,v107)))

private def edges7x115 : Table (Vertex × Vertex) := (.branch (.entry (v66,v67)) (.entry (v148,v150)))

private def edges7x116 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v14,v18)) (.entry (v180,v183))) (.entry (v97,v98)))

private def edges7x117 : Table (Vertex × Vertex) := (.branch (.entry (v56,v58)) (.entry (v137,v138)))

private def edges7x118 : Table (Vertex × Vertex) := (.branch (.entry (v35,v36)) (.entry (v116,v122)))

private def edges7x119 : Table (Vertex × Vertex) := (.branch (.entry (v77,v79)) (.entry (v159,v165)))

private def edges7x120 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v11,v12)) (.entry (v176,v177))) (.entry (v91,v94)))

private def edges7x121 : Table (Vertex × Vertex) := (.branch (.entry (v49,v50)) (.entry (v131,v132)))

private def edges7x122 : Table (Vertex × Vertex) := (.branch (.entry (v30,v32)) (.entry (v110,v111)))

private def edges7x123 : Table (Vertex × Vertex) := (.branch (.entry (v72,v73)) (.entry (v154,v155)))

private def edges7x124 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v20,v21)) (.entry (v186,v188))) (.entry (v101,v102)))

private def edges7x125 : Table (Vertex × Vertex) := (.branch (.entry (v62,v63)) (.entry (v143,v144)))

private def edges7x126 : Table (Vertex × Vertex) := (.branch (.entry (v40,v41)) (.entry (v119,v120)))

private def edges7x127 : Table (Vertex × Vertex) := (.branch (.entry (v83,v84)) (.entry (v164,v165)))

private def edges3x7 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x112 edges7x113) (.branch edges7x114 edges7x115)) (.branch (.branch edges7x116 edges7x117) (.branch edges7x118 edges7x119))) (.branch (.branch (.branch edges7x120 edges7x121) (.branch edges7x122 edges7x123)) (.branch (.branch edges7x124 edges7x125) (.branch edges7x126 edges7x127))))

def geometry : Geometry := ((.branch (.branch (.branch edges3x0 edges3x1) (.branch edges3x2 edges3x3)) (.branch (.branch edges3x4 edges3x5) (.branch edges3x6 edges3x7))) : Table (Vertex × Vertex)).lookup

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Spatial
