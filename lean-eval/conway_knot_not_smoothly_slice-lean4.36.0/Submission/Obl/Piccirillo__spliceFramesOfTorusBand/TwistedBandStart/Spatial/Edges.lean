-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedBandStart/Spatial/Edges.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.States
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.FastPickup.Data
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Table

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Spatial

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private def edges7x0 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v0,v1)) (.entry (v140,v141))) (.branch (.entry (v69,v76)) (.entry (v211,v212))))

private def edges7x1 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v34,v35)) (.entry (v176,v179))) (.entry (v103,v129)))

private def edges7x2 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v18,v19)) (.entry (v158,v161))) (.branch (.entry (v90,v92)) (.entry (v229,v230))))

private def edges7x3 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v53,v56)) (.entry (v194,v196))) (.entry (v119,v120)))

private def edges7x4 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v9,v15)) (.entry (v149,v152))) (.branch (.entry (v80,v81)) (.entry (v220,v223))))

private def edges7x5 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v43,v48)) (.entry (v185,v188))) (.entry (v113,v127)))

private def edges7x6 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v26,v30)) (.entry (v167,v170))) (.branch (.entry (v98,v102)) (.entry (v238,v239))))

private def edges7x7 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v61,v66)) (.entry (v201,v202))) (.entry (v129,v135)))

private def edges7x8 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v3,v9)) (.entry (v144,v145))) (.branch (.entry (v76,v78)) (.entry (v216,v218))))

private def edges7x9 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v40,v42)) (.entry (v181,v183))) (.entry (v109,v110)))

private def edges7x10 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v22,v23)) (.entry (v163,v164))) (.branch (.entry (v93,v98)) (.entry (v234,v235))))

private def edges7x11 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v58,v60)) (.entry (v199,v201))) (.entry (v127,v128)))

private def edges7x12 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v13,v15)) (.entry (v153,v156))) (.branch (.entry (v84,v85)) (.entry (v225,v227))))

private def edges7x13 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v50,v51)) (.entry (v190,v192))) (.entry (v117,v121)))

private def edges7x14 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v31,v32)) (.entry (v172,v173))) (.entry (v103,v106)))

private def edges7x15 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v67,v69)) (.entry (v207,v214))) (.entry (v135,v138)))

private def edges3x0 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x0 edges7x1) (.branch edges7x2 edges7x3)) (.branch (.branch edges7x4 edges7x5) (.branch edges7x6 edges7x7))) (.branch (.branch (.branch edges7x8 edges7x9) (.branch edges7x10 edges7x11)) (.branch (.branch edges7x12 edges7x13) (.branch edges7x14 edges7x15))))

private def edges7x16 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v3,v5)) (.entry (v142,v145))) (.branch (.entry (v73,v74)) (.entry (v214,v216))))

private def edges7x17 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v38,v39)) (.entry (v178,v179))) (.entry (v105,v106)))

private def edges7x18 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v18,v23)) (.entry (v159,v160))) (.branch (.entry (v93,v94)) (.entry (v232,v234))))

private def edges7x19 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v55,v56)) (.entry (v196,v199))) (.entry (v123,v124)))

private def edges7x20 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v11,v13)) (.entry (v151,v152))) (.branch (.entry (v83,v85)) (.entry (v223,v224))))

private def edges7x21 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v47,v48)) (.entry (v188,v189))) (.entry (v116,v117)))

private def edges7x22 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v28,v29)) (.entry (v168,v169))) (.branch (.entry (v101,v102)) (.entry (v239,v3))))

private def edges7x23 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v64,v65)) (.entry (v205,v206))) (.entry (v133,v134)))

private def edges7x24 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v7,v8)) (.entry (v147,v149))) (.branch (.entry (v79,v80)) (.entry (v218,v219))))

private def edges7x25 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v43,v44)) (.entry (v183,v189))) (.entry (v113,v114)))

private def edges7x26 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v25,v26)) (.entry (v165,v166))) (.branch (.entry (v97,v98)) (.entry (v237,v3))))

private def edges7x27 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v61,v62)) (.entry (v199,v205))) (.entry (v129,v131)))

private def edges7x28 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v16,v18)) (.entry (v156,v158))) (.branch (.entry (v88,v89)) (.entry (v227,v230))))

private def edges7x29 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v51,v52)) (.entry (v191,v192))) (.entry (v117,v125)))

private def edges7x30 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v33,v36)) (.entry (v174,v175))) (.entry (v103,v110)))

private def edges7x31 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v69,v72)) (.entry (v209,v212))) (.entry (v138,v140)))

private def edges3x1 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x16 edges7x17) (.branch edges7x18 edges7x19)) (.branch (.branch edges7x20 edges7x21) (.branch edges7x22 edges7x23))) (.branch (.branch (.branch edges7x24 edges7x25) (.branch edges7x26 edges7x27)) (.branch (.branch edges7x28 edges7x29) (.branch edges7x30 edges7x31))))

private def edges7x32 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v2,v3)) (.entry (v142,v143))) (.branch (.entry (v71,v72)) (.entry (v213,v214))))

private def edges7x33 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v36,v37)) (.entry (v176,v181))) (.entry (v103,v138)))

private def edges7x34 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v18,v21)) (.entry (v158,v163))) (.branch (.entry (v91,v92)) (.entry (v231,v232))))

private def edges7x35 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v53,v58)) (.entry (v196,v197))) (.entry (v121,v122)))

private def edges7x36 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v10,v11)) (.entry (v149,v156))) (.branch (.entry (v82,v83)) (.entry (v221,v222))))

private def edges7x37 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v45,v46)) (.entry (v186,v187))) (.entry (v114,v115)))

private def edges7x38 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v26,v33)) (.entry (v167,v172))) (.branch (.entry (v99,v100)) (.entry (v239,v1))))

private def edges7x39 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v62,v63)) (.entry (v203,v204))) (.entry (v131,v132)))

private def edges7x40 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v5,v6)) (.entry (v146,v147))) (.branch (.entry (v77,v78)) (.entry (v216,v220))))

private def edges7x41 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v41,v42)) (.entry (v183,v184))) (.entry (v111,v112)))

private def edges7x42 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v24,v25)) (.entry (v164,v166))) (.branch (.entry (v95,v96)) (.entry (v236,v9))))

private def edges7x43 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v59,v60)) (.entry (v199,v203))) (.entry (v128,v129)))

private def edges7x44 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v15,v16)) (.entry (v155,v156))) (.branch (.entry (v86,v87)) (.entry (v227,v228))))

private def edges7x45 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v50,v53)) (.entry (v190,v194))) (.entry (v117,v123)))

private def edges7x46 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v33,v34)) (.entry (v173,v175))) (.entry (v103,v108)))

private def edges7x47 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v69,v70)) (.entry (v209,v210))) (.entry (v137,v138)))

private def edges3x2 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x32 edges7x33) (.branch edges7x34 edges7x35)) (.branch (.branch edges7x36 edges7x37) (.branch edges7x38 edges7x39))) (.branch (.branch (.branch edges7x40 edges7x41) (.branch edges7x42 edges7x43)) (.branch (.branch edges7x44 edges7x45) (.branch edges7x46 edges7x47))))

private def edges7x48 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v3,v7)) (.entry (v142,v147))) (.branch (.entry (v75,v76)) (.entry (v215,v216))))

private def edges7x49 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v39,v40)) (.entry (v180,v181))) (.entry (v107,v108)))

private def edges7x50 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v20,v21)) (.entry (v161,v162))) (.branch (.entry (v93,v96)) (.entry (v232,v236))))

private def edges7x51 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v57,v58)) (.entry (v198,v199))) (.entry (v125,v126)))

private def edges7x52 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v12,v13)) (.entry (v153,v154))) (.branch (.entry (v83,v87)) (.entry (v224,v227))))

private def edges7x53 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v48,v50)) (.entry (v189,v196))) (.entry (v117,v119)))

private def edges7x54 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v30,v31)) (.entry (v170,v171))) (.entry (v103,v104)))

private def edges7x55 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v66,v67)) (.entry (v207,v208))) (.entry (v135,v136)))

private def edges7x56 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v9,v10)) (.entry (v149,v150))) (.branch (.entry (v79,v82)) (.entry (v220,v221))))

private def edges7x57 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v43,v46)) (.entry (v185,v186))) (.entry (v113,v116)))

private def edges7x58 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v26,v28)) (.entry (v167,v168))) (.branch (.entry (v98,v100)) (.entry (v237,v238))))

private def edges7x59 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v61,v64)) (.entry (v199,v207))) (.entry (v129,v133)))

private def edges7x60 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v16,v24)) (.entry (v158,v159))) (.branch (.entry (v89,v90)) (.entry (v227,v232))))

private def edges7x61 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v53,v54)) (.entry (v193,v194))) (.entry (v117,v127)))

private def edges7x62 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v33,v38)) (.entry (v176,v177))) (.entry (v103,v112)))

private def edges7x63 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v69,v74)) (.entry (v209,v214))) (.entry (v138,v142)))

private def edges3x3 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x48 edges7x49) (.branch edges7x50 edges7x51)) (.branch (.branch edges7x52 edges7x53) (.branch edges7x54 edges7x55))) (.branch (.branch (.branch edges7x56 edges7x57) (.branch edges7x58 edges7x59)) (.branch (.branch edges7x60 edges7x61) (.branch edges7x62 edges7x63))))

private def edges7x64 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v1,v2)) (.entry (v141,v142))) (.branch (.entry (v70,v71)) (.entry (v212,v213))))

private def edges7x65 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v35,v36)) (.entry (v176,v180))) (.entry (v103,v135)))

private def edges7x66 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v18,v20)) (.entry (v158,v162))) (.branch (.entry (v90,v93)) (.entry (v230,v231))))

private def edges7x67 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v53,v57)) (.entry (v195,v196))) (.entry (v120,v121)))

private def edges7x68 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v9,v16)) (.entry (v149,v153))) (.branch (.entry (v81,v82)) (.entry (v220,v224))))

private def edges7x69 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v44,v45)) (.entry (v185,v189))) (.entry (v113,v129)))

private def edges7x70 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v26,v32)) (.entry (v167,v171))) (.branch (.entry (v98,v103)) (.entry (v239,v0))))

private def edges7x71 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v61,v67)) (.entry (v202,v203))) (.entry (v130,v131)))

private def edges7x72 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v4,v5)) (.entry (v145,v146))) (.branch (.entry (v76,v79)) (.entry (v216,v219))))

private def edges7x73 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v40,v43)) (.entry (v182,v183))) (.entry (v110,v111)))

private def edges7x74 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v23,v24)) (.entry (v164,v165))) (.branch (.entry (v94,v95)) (.entry (v235,v236))))

private def edges7x75 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v58,v61)) (.entry (v199,v202))) (.entry (v127,v129)))

private def edges7x76 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v14,v15)) (.entry (v154,v155))) (.branch (.entry (v85,v86)) (.entry (v226,v227))))

private def edges7x77 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v50,v52)) (.entry (v190,v193))) (.entry (v117,v122)))

private def edges7x78 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v32,v33)) (.entry (v173,v174))) (.entry (v103,v107)))

private def edges7x79 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v68,v69)) (.entry (v208,v209))) (.entry (v136,v137)))

private def edges3x4 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x64 edges7x65) (.branch edges7x66 edges7x67)) (.branch (.branch edges7x68 edges7x69) (.branch edges7x70 edges7x71))) (.branch (.branch (.branch edges7x72 edges7x73) (.branch edges7x74 edges7x75)) (.branch (.branch edges7x76 edges7x77) (.branch edges7x78 edges7x79))))

private def edges7x80 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v3,v6)) (.entry (v142,v146))) (.branch (.entry (v74,v75)) (.entry (v214,v220))))

private def edges7x81 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v38,v40)) (.entry (v179,v180))) (.entry (v106,v107)))

private def edges7x82 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v19,v20)) (.entry (v160,v161))) (.branch (.entry (v93,v95)) (.entry (v232,v235))))

private def edges7x83 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v56,v57)) (.entry (v197,v198))) (.entry (v124,v125)))

private def edges7x84 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v11,v15)) (.entry (v152,v153))) (.branch (.entry (v83,v86)) (.entry (v224,v225))))

private def edges7x85 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v48,v49)) (.entry (v189,v190))) (.entry (v117,v118)))

private def edges7x86 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v29,v30)) (.entry (v169,v170))) (.entry (v102,v103)))

private def edges7x87 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v65,v66)) (.entry (v206,v207))) (.entry (v134,v135)))

private def edges7x88 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v8,v9)) (.entry (v148,v149))) (.branch (.entry (v79,v81)) (.entry (v219,v220))))

private def edges7x89 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v43,v45)) (.entry (v184,v185))) (.entry (v113,v115)))

private def edges7x90 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v26,v27)) (.entry (v166,v167))) (.branch (.entry (v98,v99)) (.entry (v237,v9))))

private def edges7x91 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v61,v63)) (.entry (v199,v206))) (.entry (v129,v132)))

private def edges7x92 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v16,v23)) (.entry (v157,v158))) (.branch (.entry (v88,v90)) (.entry (v227,v231))))

private def edges7x93 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v52,v53)) (.entry (v192,v193))) (.entry (v117,v126)))

private def edges7x94 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v33,v37)) (.entry (v175,v176))) (.entry (v103,v111)))

private def edges7x95 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v69,v73)) (.entry (v209,v213))) (.entry (v138,v141)))

private def edges3x5 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x80 edges7x81) (.branch edges7x82 edges7x83)) (.branch (.branch edges7x84 edges7x85) (.branch edges7x86 edges7x87))) (.branch (.branch (.branch edges7x88 edges7x89) (.branch edges7x90 edges7x91)) (.branch (.branch edges7x92 edges7x93) (.branch edges7x94 edges7x95))))

private def edges7x96 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v3,v4)) (.entry (v142,v144))) (.branch (.entry (v72,v73)) (.entry (v214,v215))))

private def edges7x97 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v37,v38)) (.entry (v177,v178))) (.entry (v104,v105)))

private def edges7x98 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v18,v22)) (.entry (v158,v164))) (.branch (.entry (v92,v93)) (.entry (v232,v233))))

private def edges7x99 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v54,v55)) (.entry (v196,v198))) (.entry (v122,v123)))

private def edges7x100 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v11,v12)) (.entry (v150,v151))) (.branch (.entry (v83,v84)) (.entry (v222,v223))))

private def edges7x101 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v46,v47)) (.entry (v187,v188))) (.entry (v115,v116)))

private def edges7x102 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v27,v28)) (.entry (v167,v173))) (.branch (.entry (v100,v101)) (.entry (v239,v2))))

private def edges7x103 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v63,v64)) (.entry (v204,v205))) (.entry (v132,v133)))

private def edges7x104 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v6,v7)) (.entry (v147,v148))) (.branch (.entry (v78,v79)) (.entry (v217,v218))))

private def edges7x105 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v42,v43)) (.entry (v183,v185))) (.entry (v112,v113)))

private def edges7x106 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v24,v26)) (.entry (v164,v167))) (.branch (.entry (v96,v97)) (.entry (v236,v237))))

private def edges7x107 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v60,v61)) (.entry (v199,v204))) (.entry (v129,v130)))

private def edges7x108 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v16,v17)) (.entry (v156,v157))) (.branch (.entry (v87,v88)) (.entry (v227,v229))))

private def edges7x109 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v50,v58)) (.entry (v190,v196))) (.entry (v117,v124)))

private def edges7x110 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v33,v35)) (.entry (v173,v176))) (.entry (v103,v109)))

private def edges7x111 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v69,v71)) (.entry (v209,v211))) (.entry (v138,v139)))

private def edges3x6 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x96 edges7x97) (.branch edges7x98 edges7x99)) (.branch (.branch edges7x100 edges7x101) (.branch edges7x102 edges7x103))) (.branch (.branch (.branch edges7x104 edges7x105) (.branch edges7x106 edges7x107)) (.branch (.branch edges7x108 edges7x109) (.branch edges7x110 edges7x111))))

private def edges7x112 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v3,v8)) (.entry (v143,v144))) (.branch (.entry (v76,v77)) (.entry (v216,v217))))

private def edges7x113 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v40,v41)) (.entry (v181,v182))) (.entry (v108,v109)))

private def edges7x114 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v21,v22)) (.entry (v162,v163))) (.branch (.entry (v93,v97)) (.entry (v233,v234))))

private def edges7x115 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v58,v59)) (.entry (v199,v200))) (.entry (v126,v127)))

private def edges7x116 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v13,v14)) (.entry (v153,v155))) (.branch (.entry (v83,v88)) (.entry (v225,v226))))

private def edges7x117 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v49,v50)) (.entry (v190,v191))) (.entry (v117,v120)))

private def edges7x118 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v30,v32)) (.entry (v171,v172))) (.entry (v103,v105)))

private def edges7x119 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v67,v68)) (.entry (v207,v209))) (.entry (v135,v137)))

private def edges7x120 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v9,v11)) (.entry (v149,v151))) (.branch (.entry (v79,v83)) (.entry (v220,v222))))

private def edges7x121 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v43,v47)) (.entry (v185,v187))) (.entry (v113,v117)))

private def edges7x122 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v26,v29)) (.entry (v167,v169))) (.branch (.entry (v98,v101)) (.entry (v238,v3))))

private def edges7x123 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v61,v65)) (.entry (v200,v201))) (.entry (v129,v134)))

private def edges7x124 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v17,v18)) (.entry (v158,v160))) (.branch (.entry (v90,v91)) (.entry (v228,v229))))

private def edges7x125 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v53,v55)) (.entry (v194,v195))) (.entry (v118,v119)))

private def edges7x126 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v33,v40)) (.entry (v176,v178))) (.entry (v103,v113)))

private def edges7x127 : Table (Vertex × Vertex) := (.branch (.branch (.entry (v69,v75)) (.entry (v210,v211))) (.entry (v139,v140)))

private def edges3x7 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x112 edges7x113) (.branch edges7x114 edges7x115)) (.branch (.branch edges7x116 edges7x117) (.branch edges7x118 edges7x119))) (.branch (.branch (.branch edges7x120 edges7x121) (.branch edges7x122 edges7x123)) (.branch (.branch edges7x124 edges7x125) (.branch edges7x126 edges7x127))))

def geometry : Geometry := ((.branch (.branch (.branch edges3x0 edges3x1) (.branch edges3x2 edges3x3)) (.branch (.branch edges3x4 edges3x5) (.branch edges3x6 edges3x7))) : Table (Vertex × Vertex)).lookup

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Spatial
