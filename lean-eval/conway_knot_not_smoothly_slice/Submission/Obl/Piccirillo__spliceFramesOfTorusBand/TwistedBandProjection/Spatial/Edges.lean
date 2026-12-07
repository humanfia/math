-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedBandProjection/Spatial/Edges.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjection.States
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.FastPickup.Data
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Table

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjection.Spatial

open FastPickup MeshCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private def edges7x0 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v0,v1)) (.entry (v394,v403))) (.entry (v204,v205))) (.branch (.branch (.entry (v112,v116)) (.entry (v487,v488))) (.entry (v304,v228)))) (.branch (.branch (.branch (.entry (v52,v53)) (.entry (v443,v322))) (.entry (v256,v248))) (.branch (.branch (.entry (v150,v151)) (.entry (v529,v382))) (.entry (v347,v348)))))

private def edges7x1 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v28,v504)) (.entry (v429,v133))) (.entry (v225,v227))) (.branch (.branch (.entry (v127,v51)) (.entry (v509,v289))) (.entry (v316,v317)))) (.branch (.branch (.branch (.entry (v79,v121)) (.entry (v462,v173))) (.entry (v286,v258))) (.branch (.branch (.entry (v175,v176)) (.entry (v557,v545))) (.entry (v368,v393)))))

private def edges7x2 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v15,v16)) (.entry (v410,v411))) (.entry (v223,v209))) (.branch (.branch (.entry (v126,v86)) (.entry (v502,v450))) (.entry (v309,v303)))) (.branch (.branch (.branch (.entry (v66,v74)) (.entry (v444,v445))) (.entry (v271,v272))) (.branch (.branch (.entry (v156,v36)) (.entry (v554,v430))) (.entry (v365,v363)))))

private def edges7x3 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v41,v42)) (.entry (v437,v64))) (.entry (v238,v239))) (.branch (.branch (.entry (v130,v131)) (.entry (v510,v516))) (.entry (v345,v177)))) (.branch (.branch (.branch (.entry (v105,v106)) (.entry (v482,v326))) (.entry (v288,v289))) (.branch (.branch (.entry (v190,v184)) (.entry (v575,v576))) (.entry (v383,v421)))))

private def edges7x4 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v8,v9)) (.entry (v396,v397))) (.entry (v213,v214))) (.branch (.branch (.entry (v121,v122)) (.entry (v488,v489))) (.entry (v308,v307)))) (.branch (.branch (.branch (.entry (v60,v63)) (.entry (v443,v471))) (.entry (v264,v265))) (.branch (.branch (.entry (v153,v140)) (.entry (v542,v258))) (.entry (v358,v333)))))

private def edges7x5 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v36,v70)) (.entry (v429,v448))) (.entry (v228,v229))) (.branch (.branch (.entry (v127,v163)) (.entry (v510,v236))) (.entry (v331,v332)))) (.branch (.branch (.branch (.entry (v93,v94)) (.entry (v470,v472))) (.entry (v287,v330))) (.branch (.branch (.entry (v188,v14)) (.entry (v562,v563))) (.entry (v370,v371)))))

private def edges7x6 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v22,v346)) (.entry (v420,v421))) (.entry (v224,v197))) (.branch (.branch (.entry (v126,v114)) (.entry (v503,v523))) (.entry (v311,v321)))) (.branch (.branch (.branch (.entry (v74,v8)) (.entry (v456,v457))) (.entry (v284,v28))) (.branch (.branch (.entry (v165,v166)) (.entry (v556,v533))) (.entry (v366,v361)))))

private def edges7x7 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v55)) (.entry (v442,v434))) (.entry (v248,v249))) (.branch (.branch (.entry (v139,v146)) (.entry (v517,v336))) (.entry (v345,v381)))) (.branch (.branch (.branch (.entry (v110,v91)) (.entry (v487,v398))) (.entry (v300,v167))) (.branch (.branch (.entry (v191,v254)) (.entry (v578,v573))) (.entry (v389,v183)))))

private def edges7x8 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v3,v207)) (.entry (v394,v411))) (.entry (v208,v34))) (.branch (.branch (.entry (v116,v117)) (.entry (v487,v496))) (.entry (v305,v306)))) (.branch (.branch (.branch (.entry (v57,v59)) (.entry (v443,v463))) (.entry (v257,v286))) (.branch (.branch (.entry (v152,v132)) (.entry (v535,v536))) (.entry (v354,v355)))))

private def edges7x9 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v34,v35)) (.entry (v429,v410))) (.entry (v225,v235))) (.branch (.branch (.entry (v127,v108)) (.entry (v509,v300))) (.entry (v324,v325)))) (.branch (.branch (.branch (.entry (v85,v86)) (.entry (v463,v464))) (.entry (v286,v266))) (.branch (.branch (.entry (v183,v184)) (.entry (v557,v563))) (.entry (v368,v422)))))

private def edges7x10 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v17,v112)) (.entry (v415,v418))) (.entry (v223,v217))) (.branch (.branch (.entry (v126,v94)) (.entry (v503,v380))) (.entry (v311,v313)))) (.branch (.branch (.branch (.entry (v69,v13)) (.entry (v451,v452))) (.entry (v277,v278))) (.branch (.branch (.entry (v160,v166)) (.entry (v554,v552))) (.entry (v366,v353)))))

private def edges7x11 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v47)) (.entry (v442,v5))) (.entry (v243,v244))) (.branch (.branch (.entry (v136,v137)) (.entry (v512,v513))) (.entry (v345,v373)))) (.branch (.branch (.branch (.entry (v110,v83)) (.entry (v485,v324))) (.entry (v292,v293))) (.branch (.branch (.entry (v191,v238)) (.entry (v578,v565))) (.entry (v386,v418)))))

private def edges7x12 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v11,v190)) (.entry (v404,v405))) (.entry (v220,v221))) (.branch (.branch (.entry (v123,v124)) (.entry (v496,v497))) (.entry (v309,v295)))) (.branch (.branch (.branch (.entry (v64,v65)) (.entry (v443,v479))) (.entry (v267,v520))) (.branch (.branch (.entry (v153,v148)) (.entry (v550,v551))) (.entry (v361,v331)))))

private def edges7x13 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v39,v40)) (.entry (v431,v432))) (.entry (v234,v510))) (.branch (.branch (.entry (v127,v171)) (.entry (v510,v354))) (.entry (v339,v340)))) (.branch (.branch (.branch (.entry (v99,v123)) (.entry (v478,v479))) (.entry (v287,v338))) (.branch (.branch (.entry (v190,v176)) (.entry (v569,v570))) (.entry (v376,v377)))))

private def edges7x14 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v26,v273)) (.entry (v428,v416))) (.entry (v224,v205))) (.branch (.branch (.entry (v126,v125)) (.entry (v503,v531))) (.entry (v311,v329)))) (.branch (.branch (.branch (.entry (v78,v61)) (.entry (v461,v208))) (.entry (v285,v279))) (.branch (.branch (.entry (v171,v172)) (.entry (v556,v541))) (.entry (v368,v188)))))

private def edges7x15 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v44,v45)) (.entry (v443,v314))) (.entry (v252,v253))) (.branch (.branch (.entry (v144,v145)) (.entry (v523,v524))) (.entry (v345,v389)))) (.branch (.branch (.branch (.entry (v110,v99)) (.entry (v487,v439))) (.entry (v302,v158))) (.branch (.entry (v198,v199)) (.entry (v394,v395)))))

private def edges3x0 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x0 edges7x1) (.branch edges7x2 edges7x3)) (.branch (.branch edges7x4 edges7x5) (.branch edges7x6 edges7x7))) (.branch (.branch (.branch edges7x8 edges7x9) (.branch edges7x10 edges7x11)) (.branch (.branch edges7x12 edges7x13) (.branch edges7x14 edges7x15))))

private def edges7x16 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v1,v2)) (.entry (v394,v407))) (.entry (v205,v548))) (.branch (.branch (.entry (v113,v116)) (.entry (v487,v492))) (.entry (v305,v16)))) (.branch (.branch (.branch (.entry (v55,v79)) (.entry (v443,v434))) (.entry (v256,v252))) (.branch (.branch (.entry (v152,v32)) (.entry (v531,v518))) (.entry (v350,v351)))))

private def edges7x17 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v31,v32)) (.entry (v429,v406))) (.entry (v225,v231))) (.branch (.branch (.entry (v127,v55)) (.entry (v509,v296))) (.entry (v320,v321)))) (.branch (.branch (.branch (.entry (v81,v82)) (.entry (v462,v457))) (.entry (v286,v262))) (.branch (.branch (.entry (v179,v180)) (.entry (v557,v559))) (.entry (v368,v418)))))

private def edges7x18 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v16,v270)) (.entry (v413,v414))) (.entry (v223,v213))) (.branch (.branch (.entry (v126,v90)) (.entry (v503,v376))) (.entry (v311,v8)))) (.branch (.branch (.branch (.entry (v67,v8)) (.entry (v447,v448))) (.entry (v274,v275))) (.branch (.branch (.entry (v159,v166)) (.entry (v554,v548))) (.entry (v366,v349)))))

private def edges7x19 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v41)) (.entry (v439,v440))) (.entry (v240,v255))) (.branch (.branch (.entry (v134,v135)) (.entry (v510,v545))) (.entry (v345,v181)))) (.branch (.branch (.branch (.entry (v109,v44)) (.entry (v483,v484))) (.entry (v290,v291))) (.branch (.branch (.entry (v190,v188)) (.entry (v578,v251))) (.entry (v385,v386)))))

private def edges7x20 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v10,v11)) (.entry (v400,v401))) (.entry (v216,v217))) (.branch (.branch (.entry (v123,v100)) (.entry (v492,v493))) (.entry (v309,v291)))) (.branch (.branch (.branch (.entry (v62,v1)) (.entry (v443,v475))) (.entry (v267,v345))) (.branch (.branch (.entry (v153,v144)) (.entry (v546,v547))) (.entry (v359,v360)))))

private def edges7x21 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v38,v39)) (.entry (v429,v452))) (.entry (v231,v232))) (.branch (.branch (.entry (v127,v167)) (.entry (v510,v350))) (.entry (v335,v336)))) (.branch (.branch (.branch (.entry (v96,v111)) (.entry (v474,v475))) (.entry (v287,v334))) (.branch (.branch (.entry (v190,v13)) (.entry (v565,v566))) (.entry (v372,v247)))))

private def edges7x22 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v23,v330)) (.entry (v424,v425))) (.entry (v224,v201))) (.branch (.branch (.entry (v126,v118)) (.entry (v503,v527))) (.entry (v311,v325)))) (.branch (.branch (.branch (.entry (v76,v71)) (.entry (v458,v459))) (.entry (v285,v275))) (.branch (.branch (.entry (v168,v170)) (.entry (v556,v537))) (.entry (v367,v330)))))

private def edges7x23 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v106)) (.entry (v442,v438))) (.entry (v249,v578))) (.branch (.branch (.entry (v141,v142)) (.entry (v519,v520))) (.entry (v345,v385)))) (.branch (.branch (.branch (.entry (v110,v95)) (.entry (v487,v402))) (.entry (v300,v462))) (.branch (.branch (.entry (v194,v195)) (.entry (v578,v577))) (.entry (v392,v391)))))

private def edges7x24 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v6,v7)) (.entry (v394,v439))) (.entry (v210,v211))) (.branch (.branch (.entry (v118,v120)) (.entry (v487,v500))) (.entry (v306,v272)))) (.branch (.branch (.branch (.entry (v59,v60)) (.entry (v443,v467))) (.entry (v261,v262))) (.branch (.branch (.entry (v152,v136)) (.entry (v539,v540))) (.entry (v356,v357)))))

private def edges7x25 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v35,v36)) (.entry (v429,v444))) (.entry (v225,v271))) (.branch (.branch (.entry (v127,v159)) (.entry (v509,v506))) (.entry (v327,v328)))) (.branch (.branch (.branch (.entry (v89,v90)) (.entry (v467,v468))) (.entry (v287,v24))) (.branch (.branch (.entry (v185,v186)) (.entry (v558,v559))) (.entry (v368,v426)))))

private def edges7x26 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v20,v21)) (.entry (v417,v418))) (.entry (v223,v221))) (.branch (.branch (.entry (v126,v98)) (.entry (v503,v519))) (.entry (v311,v317)))) (.branch (.branch (.branch (.entry (v71,v72)) (.entry (v453,v461))) (.entry (v280,v281))) (.branch (.branch (.entry (v162,v164)) (.entry (v555,v463))) (.entry (v366,v357)))))

private def edges7x27 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v51)) (.entry (v442,v430))) (.entry (v246,v15))) (.branch (.branch (.entry (v138,v149)) (.entry (v515,v336))) (.entry (v345,v377)))) (.branch (.branch (.branch (.entry (v110,v87)) (.entry (v486,v324))) (.entry (v296,v297))) (.branch (.branch (.entry (v191,v242)) (.entry (v578,v569))) (.entry (v388,v393)))))

private def edges7x28 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v13,v188)) (.entry (v406,v407))) (.entry (v222,v191))) (.branch (.branch (.entry (v126,v21)) (.entry (v500,v501))) (.entry (v309,v299)))) (.branch (.branch (.branch (.entry (v65,v66)) (.entry (v443,v483))) (.entry (v268,v269))) (.branch (.branch (.entry (v154,v36)) (.entry (v552,v553))) (.entry (v362,v331)))))

private def edges7x29 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v40,v43)) (.entry (v433,v463))) (.entry (v235,v236))) (.branch (.branch (.entry (v128,v30)) (.entry (v510,v512))) (.entry (v343,v344)))) (.branch (.branch (.branch (.entry (v102,v103)) (.entry (v481,v329))) (.entry (v287,v342))) (.branch (.branch (.entry (v190,v180)) (.entry (v573,v574))) (.entry (v380,v381)))))

private def edges7x30 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v28,v29)) (.entry (v429,v129))) (.entry (v225,v22))) (.branch (.branch (.entry (v127,v47)) (.entry (v507,v508))) (.entry (v312,v313)))) (.branch (.branch (.branch (.entry (v79,v56)) (.entry (v462,v82))) (.entry (v285,v283))) (.branch (.branch (.entry (v173,v121)) (.entry (v557,v513))) (.entry (v368,v372)))))

private def edges7x31 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v48,v49)) (.entry (v443,v318))) (.entry (v255,v241))) (.branch (.branch (.entry (v146,v148)) (.entry (v527,v528))) (.entry (v345,v393)))) (.branch (.branch (.branch (.entry (v110,v103)) (.entry (v487,v445))) (.entry (v303,v158))) (.branch (.entry (v201,v202)) (.entry (v394,v399)))))

private def edges3x1 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x16 edges7x17) (.branch edges7x18 edges7x19)) (.branch (.branch edges7x20 edges7x21) (.branch edges7x22 edges7x23))) (.branch (.branch (.branch edges7x24 edges7x25) (.branch edges7x26 edges7x27)) (.branch (.branch edges7x28 edges7x29) (.branch edges7x30 edges7x31))))

private def edges7x32 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v0,v59)) (.entry (v394,v405))) (.entry (v205,v430))) (.branch (.branch (.entry (v112,v120)) (.entry (v487,v490))) (.entry (v304,v307)))) (.branch (.branch (.branch (.entry (v54,v55)) (.entry (v443,v363))) (.entry (v256,v250))) (.branch (.branch (.entry (v152,v30)) (.entry (v530,v383))) (.entry (v348,v349)))))

private def edges7x33 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v29,v128)) (.entry (v429,v135))) (.entry (v225,v229))) (.branch (.branch (.entry (v127,v53)) (.entry (v509,v294))) (.entry (v318,v319)))) (.branch (.branch (.branch (.entry (v80,v81)) (.entry (v462,v455))) (.entry (v286,v260))) (.branch (.branch (.entry (v177,v178)) (.entry (v557,v547))) (.entry (v368,v416)))))

private def edges7x34 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v16,v17)) (.entry (v412,v413))) (.entry (v223,v211))) (.branch (.branch (.entry (v126,v88)) (.entry (v503,v374))) (.entry (v310,v40)))) (.branch (.branch (.branch (.entry (v66,v363)) (.entry (v446,v447))) (.entry (v273,v274))) (.branch (.branch (.entry (v158,v159)) (.entry (v554,v432))) (.entry (v366,v347)))))

private def edges7x35 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v42,v0)) (.entry (v438,v6))) (.entry (v239,v240))) (.branch (.branch (.entry (v132,v133)) (.entry (v510,v543))) (.entry (v345,v179)))) (.branch (.branch (.branch (.entry (v107,v108)) (.entry (v482,v483))) (.entry (v289,v290))) (.branch (.branch (.entry (v190,v186)) (.entry (v577,v228))) (.entry (v384,v419)))))

private def edges7x36 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v9,v257)) (.entry (v398,v399))) (.entry (v215,v216))) (.branch (.branch (.entry (v123,v20)) (.entry (v490,v491))) (.entry (v309,v289)))) (.branch (.branch (.branch (.entry (v61,v1)) (.entry (v443,v473))) (.entry (v266,v267))) (.branch (.branch (.entry (v153,v142)) (.entry (v544,v545))) (.entry (v358,v359)))))

private def edges7x37 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v37,v38)) (.entry (v429,v450))) (.entry (v229,v230))) (.branch (.branch (.entry (v127,v165)) (.entry (v510,v347))) (.entry (v333,v334)))) (.branch (.branch (.branch (.entry (v95,v96)) (.entry (v472,v473))) (.entry (v287,v332))) (.branch (.branch (.entry (v189,v154)) (.entry (v563,v514))) (.entry (v371,v372)))))

private def edges7x38 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v23,v24)) (.entry (v422,v423))) (.entry (v224,v199))) (.branch (.branch (.entry (v126,v116)) (.entry (v503,v525))) (.entry (v311,v323)))) (.branch (.branch (.branch (.entry (v75,v12)) (.entry (v457,v458))) (.entry (v285,v273))) (.branch (.branch (.entry (v167,v168)) (.entry (v556,v535))) (.entry (v366,v367)))))

private def edges7x39 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v104)) (.entry (v442,v436))) (.entry (v249,v251))) (.branch (.branch (.entry (v140,v141)) (.entry (v518,v519))) (.entry (v345,v383)))) (.branch (.branch (.branch (.entry (v110,v93)) (.entry (v487,v400))) (.entry (v300,v454))) (.branch (.branch (.entry (v192,v193)) (.entry (v578,v575))) (.entry (v390,v389)))))

private def edges7x40 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v4,v5)) (.entry (v394,v413))) (.entry (v208,v223))) (.branch (.branch (.entry (v117,v118)) (.entry (v487,v498))) (.entry (v305,v308)))) (.branch (.branch (.branch (.entry (v58,v59)) (.entry (v443,v465))) (.entry (v259,v260))) (.branch (.branch (.entry (v152,v134)) (.entry (v537,v538))) (.entry (v356,v335)))))

private def edges7x41 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v34,v151)) (.entry (v429,v412))) (.entry (v225,v237))) (.branch (.branch (.entry (v127,v157)) (.entry (v509,v456))) (.entry (v326,v327)))) (.branch (.branch (.branch (.entry (v87,v88)) (.entry (v465,v466))) (.entry (v286,v268))) (.branch (.branch (.entry (v184,v185)) (.entry (v557,v580))) (.entry (v368,v424)))))

private def edges7x42 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v18,v19)) (.entry (v416,v417))) (.entry (v223,v219))) (.branch (.branch (.entry (v126,v96)) (.entry (v503,v382))) (.entry (v311,v315)))) (.branch (.branch (.branch (.entry (v70,v72)) (.entry (v453,v209))) (.entry (v278,v280))) (.branch (.branch (.entry (v161,v164)) (.entry (v554,v555))) (.entry (v366,v355)))))

private def edges7x43 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v49)) (.entry (v442,v206))) (.entry (v244,v245))) (.branch (.branch (.entry (v138,v139)) (.entry (v514,v336))) (.entry (v345,v375)))) (.branch (.branch (.branch (.entry (v110,v85)) (.entry (v485,v486))) (.entry (v294,v295))) (.branch (.branch (.entry (v191,v240)) (.entry (v578,v567))) (.entry (v387,v418)))))

private def edges7x44 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v12,v69)) (.entry (v405,v429))) (.entry (v221,v138))) (.branch (.branch (.entry (v124,v21)) (.entry (v498,v499))) (.entry (v309,v297)))) (.branch (.branch (.branch (.entry (v64,v363)) (.entry (v443,v481))) (.entry (v267,v522))) (.branch (.branch (.entry (v153,v150)) (.entry (v552,v464))) (.entry (v361,v362)))))

private def edges7x45 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v39,v289)) (.entry (v433,v434))) (.entry (v234,v557))) (.branch (.branch (.entry (v127,v173)) (.entry (v510,v356))) (.entry (v341,v342)))) (.branch (.branch (.branch (.entry (v100,v101)) (.entry (v480,v481))) (.entry (v287,v340))) (.branch (.branch (.entry (v190,v178)) (.entry (v571,v572))) (.entry (v378,v379)))))

private def edges7x46 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v27,v28)) (.entry (v429,v32))) (.entry (v224,v207))) (.branch (.branch (.entry (v127,v45)) (.entry (v505,v506))) (.entry (v311,v364)))) (.branch (.branch (.branch (.entry (v78,v63)) (.entry (v462,v0))) (.entry (v285,v281))) (.branch (.branch (.entry (v172,v173)) (.entry (v557,v511))) (.entry (v368,v370)))))

private def edges7x47 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v46,v47)) (.entry (v443,v316))) (.entry (v253,v304))) (.branch (.branch (.entry (v145,v146)) (.entry (v525,v526))) (.entry (v345,v391)))) (.branch (.branch (.branch (.entry (v110,v101)) (.entry (v487,v441))) (.entry (v302,v303))) (.branch (.entry (v199,v200)) (.entry (v394,v397)))))

private def edges3x2 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x32 edges7x33) (.branch edges7x34 edges7x35)) (.branch (.branch edges7x36 edges7x37) (.branch edges7x38 edges7x39))) (.branch (.branch (.branch edges7x40 edges7x41) (.branch edges7x42 edges7x43)) (.branch (.branch edges7x44 edges7x45) (.branch edges7x46 edges7x47))))

private def edges7x48 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v3,v4)) (.entry (v394,v409))) (.entry (v206,v207))) (.branch (.branch (.entry (v114,v116)) (.entry (v487,v494))) (.entry (v305,v271)))) (.branch (.branch (.branch (.entry (v56,v42)) (.entry (v443,v436))) (.entry (v257,v10))) (.branch (.branch (.entry (v152,v130)) (.entry (v533,v534))) (.entry (v352,v353)))))

private def edges7x49 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v33,v34)) (.entry (v429,v408))) (.entry (v225,v233))) (.branch (.branch (.entry (v127,v106)) (.entry (v509,v298))) (.entry (v322,v323)))) (.branch (.branch (.branch (.entry (v83,v84)) (.entry (v462,v459))) (.entry (v286,v264))) (.branch (.branch (.entry (v181,v182)) (.entry (v557,v561))) (.entry (v368,v420)))))

private def edges7x50 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v17,v83)) (.entry (v414,v129))) (.entry (v223,v215))) (.branch (.branch (.entry (v126,v92)) (.entry (v503,v378))) (.entry (v311,v67)))) (.branch (.branch (.branch (.entry (v68,v69)) (.entry (v449,v450))) (.entry (v275,v276))) (.branch (.branch (.entry (v160,v161)) (.entry (v554,v550))) (.entry (v366,v351)))))

private def edges7x51 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v45)) (.entry (v441,v395))) (.entry (v242,v243))) (.branch (.branch (.entry (v135,v136)) (.entry (v510,v547))) (.entry (v345,v268)))) (.branch (.branch (.branch (.entry (v110,v19)) (.entry (v484,v326))) (.entry (v291,v292))) (.branch (.branch (.entry (v191,v192)) (.entry (v578,v304))) (.entry (v385,v419)))))

private def edges7x52 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v11,v68)) (.entry (v402,v403))) (.entry (v218,v219))) (.branch (.branch (.entry (v123,v102)) (.entry (v494,v495))) (.entry (v309,v293)))) (.branch (.branch (.branch (.entry (v63,v1)) (.entry (v443,v477))) (.entry (v267,v503))) (.branch (.branch (.entry (v153,v146)) (.entry (v548,v549))) (.entry (v360,v333)))))

private def edges7x53 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v38,v505)) (.entry (v429,v461))) (.entry (v233,v234))) (.branch (.branch (.entry (v127,v169)) (.entry (v510,v352))) (.entry (v337,v338)))) (.branch (.branch (.branch (.entry (v98,v99)) (.entry (v476,v477))) (.entry (v287,v336))) (.branch (.branch (.entry (v190,v69)) (.entry (v567,v568))) (.entry (v374,v375)))))

private def edges7x54 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v25,v26)) (.entry (v426,v369))) (.entry (v224,v203))) (.branch (.branch (.entry (v126,v120)) (.entry (v503,v529))) (.entry (v311,v327)))) (.branch (.branch (.branch (.entry (v77,v58)) (.entry (v459,v460))) (.entry (v285,v277))) (.branch (.branch (.entry (v170,v171)) (.entry (v556,v539))) (.entry (v368,v183)))))

private def edges7x55 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v108)) (.entry (v443,v312))) (.entry (v251,v252))) (.branch (.branch (.entry (v142,v144)) (.entry (v521,v522))) (.entry (v345,v387)))) (.branch (.branch (.branch (.entry (v110,v97)) (.entry (v487,v404))) (.entry (v301,v167))) (.branch (.branch (.entry (v196,v197)) (.entry (v580,v581))) (.entry (v394,v29)))))

private def edges7x56 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v7,v8)) (.entry (v394,v441))) (.entry (v211,v213))) (.branch (.branch (.entry (v120,v22)) (.entry (v487,v502))) (.entry (v307,v227)))) (.branch (.branch (.branch (.entry (v60,v1)) (.entry (v443,v469))) (.entry (v262,v264))) (.branch (.branch (.entry (v153,v138)) (.entry (v541,v542))) (.entry (v357,v335)))))

private def edges7x57 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v35,v189)) (.entry (v429,v446))) (.entry (v226,v227))) (.branch (.branch (.entry (v127,v161)) (.entry (v509,v508))) (.entry (v329,v257)))) (.branch (.branch (.branch (.entry (v91,v92)) (.entry (v469,v470))) (.entry (v287,v26))) (.branch (.branch (.entry (v186,v187)) (.entry (v560,v561))) (.entry (v368,v428)))))

private def edges7x58 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v21,v120)) (.entry (v419,v420))) (.entry (v224,v195))) (.branch (.branch (.entry (v126,v112)) (.entry (v503,v521))) (.entry (v311,v319)))) (.branch (.branch (.branch (.entry (v73,v7)) (.entry (v455,v456))) (.entry (v282,v283))) (.branch (.branch (.entry (v164,v165)) (.entry (v556,v329))) (.entry (v366,v359)))))

private def edges7x59 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v53)) (.entry (v442,v432))) (.entry (v246,v256))) (.branch (.branch (.entry (v139,v142)) (.entry (v516,v336))) (.entry (v345,v379)))) (.branch (.branch (.branch (.entry (v110,v89)) (.entry (v487,v396))) (.entry (v298,v299))) (.branch (.branch (.entry (v191,v244)) (.entry (v578,v571))) (.entry (v388,v418)))))

private def edges7x60 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v14,v246)) (.entry (v408,v409))) (.entry (v222,v240))) (.branch (.branch (.entry (v126,v84)) (.entry (v501,v502))) (.entry (v309,v301)))) (.branch (.branch (.branch (.entry (v66,v8)) (.entry (v443,v485))) (.entry (v269,v175))) (.branch (.branch (.entry (v154,v156)) (.entry (v553,v464))) (.entry (v363,v364)))))

private def edges7x61 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v40,v127)) (.entry (v435,v436))) (.entry (v237,v22))) (.branch (.branch (.entry (v128,v152)) (.entry (v510,v514))) (.entry (v345,v175)))) (.branch (.branch (.branch (.entry (v104,v105)) (.entry (v481,v532))) (.entry (v287,v344))) (.branch (.branch (.entry (v190,v182)) (.entry (v574,v575))) (.entry (v382,v383)))))

private def edges7x62 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v28,v439)) (.entry (v429,v131))) (.entry (v225,v120))) (.branch (.branch (.entry (v127,v49)) (.entry (v509,v0))) (.entry (v314,v315)))) (.branch (.branch (.branch (.entry (v79,v81)) (.entry (v462,v168))) (.entry (v286,v10))) (.branch (.branch (.entry (v174,v55)) (.entry (v557,v543))) (.entry (v368,v391)))))

private def edges7x63 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v50,v51)) (.entry (v443,v320))) (.entry (v256,v15))) (.branch (.branch (.entry (v148,v149)) (.entry (v528,v421))) (.entry (v346,v347)))) (.branch (.branch (.branch (.entry (v111,v97)) (.entry (v487,v448))) (.entry (v304,v16))) (.branch (.entry (v202,v204)) (.entry (v394,v401)))))

private def edges3x3 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x48 edges7x49) (.branch edges7x50 edges7x51)) (.branch (.branch edges7x52 edges7x53) (.branch edges7x54 edges7x55))) (.branch (.branch (.branch edges7x56 edges7x57) (.branch edges7x58 edges7x59)) (.branch (.branch edges7x60 edges7x61) (.branch edges7x62 edges7x63))))

private def edges7x64 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v0,v57)) (.entry (v394,v404))) (.entry (v205,v206))) (.branch (.branch (.entry (v112,v118)) (.entry (v487,v489))) (.entry (v304,v305)))) (.branch (.branch (.branch (.entry (v53,v54)) (.entry (v443,v323))) (.entry (v256,v249))) (.branch (.branch (.entry (v151,v35)) (.entry (v529,v383))) (.entry (v347,v349)))))

private def edges7x65 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v29,v30)) (.entry (v429,v134))) (.entry (v225,v228))) (.branch (.branch (.entry (v127,v52)) (.entry (v509,v293))) (.entry (v317,v318)))) (.branch (.branch (.branch (.entry (v79,v122)) (.entry (v462,v454))) (.entry (v286,v259))) (.branch (.branch (.entry (v176,v177)) (.entry (v557,v546))) (.entry (v368,v415)))))

private def edges7x66 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v15,v253)) (.entry (v411,v412))) (.entry (v223,v210))) (.branch (.branch (.entry (v126,v87)) (.entry (v503,v373))) (.entry (v309,v310)))) (.branch (.branch (.branch (.entry (v66,v311)) (.entry (v445,v446))) (.entry (v272,v226))) (.branch (.branch (.entry (v157,v158)) (.entry (v554,v431))) (.entry (v366,v23)))))

private def edges7x67 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v41,v56)) (.entry (v437,v438))) (.entry (v238,v240))) (.branch (.branch (.entry (v131,v132)) (.entry (v510,v517))) (.entry (v345,v178)))) (.branch (.branch (.branch (.entry (v106,v107)) (.entry (v482,v328))) (.entry (v288,v309))) (.branch (.branch (.entry (v190,v185)) (.entry (v576,v577))) (.entry (v384,v385)))))

private def edges7x68 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v9,v10)) (.entry (v397,v398))) (.entry (v214,v215))) (.branch (.branch (.entry (v122,v80)) (.entry (v489,v490))) (.entry (v309,v40)))) (.branch (.branch (.branch (.entry (v60,v78)) (.entry (v443,v472))) (.entry (v265,v266))) (.branch (.branch (.entry (v153,v141)) (.entry (v543,v544))) (.entry (v358,v334)))))

private def edges7x69 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v36,v72)) (.entry (v429,v449))) (.entry (v228,v230))) (.branch (.branch (.entry (v127,v164)) (.entry (v510,v237))) (.entry (v332,v333)))) (.branch (.branch (.branch (.entry (v94,v95)) (.entry (v471,v472))) (.entry (v287,v331))) (.branch (.branch (.entry (v189,v36)) (.entry (v563,v336))) (.entry (v371,v247)))))

private def edges7x70 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v22,v347)) (.entry (v421,v422))) (.entry (v224,v198))) (.branch (.branch (.entry (v126,v115)) (.entry (v503,v524))) (.entry (v311,v322)))) (.branch (.branch (.branch (.entry (v74,v67)) (.entry (v456,v459))) (.entry (v285,v27))) (.branch (.branch (.entry (v166,v167)) (.entry (v556,v534))) (.entry (v366,v362)))))

private def edges7x71 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v56)) (.entry (v442,v435))) (.entry (v249,v250))) (.branch (.branch (.entry (v139,v148)) (.entry (v517,v356))) (.entry (v345,v382)))) (.branch (.branch (.branch (.entry (v110,v92)) (.entry (v487,v399))) (.entry (v300,v301))) (.branch (.branch (.entry (v191,v255)) (.entry (v578,v574))) (.entry (v390,v183)))))

private def edges7x72 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v3,v224)) (.entry (v394,v412))) (.entry (v208,v209))) (.branch (.branch (.entry (v116,v118)) (.entry (v487,v497))) (.entry (v305,v307)))) (.branch (.branch (.branch (.entry (v57,v77)) (.entry (v443,v464))) (.entry (v258,v259))) (.branch (.branch (.entry (v152,v133)) (.entry (v536,v537))) (.entry (v355,v356)))))

private def edges7x73 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v34,v138)) (.entry (v429,v411))) (.entry (v225,v236))) (.branch (.branch (.entry (v127,v109)) (.entry (v509,v455))) (.entry (v325,v326)))) (.branch (.branch (.branch (.entry (v86,v87)) (.entry (v464,v465))) (.entry (v286,v267))) (.branch (.branch (.entry (v183,v187)) (.entry (v557,v579))) (.entry (v368,v423)))))

private def edges7x74 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v17,v126)) (.entry (v415,v428))) (.entry (v223,v218))) (.branch (.branch (.entry (v126,v95)) (.entry (v503,v381))) (.entry (v311,v314)))) (.branch (.branch (.branch (.entry (v70,v71)) (.entry (v452,v453))) (.entry (v278,v279))) (.branch (.branch (.entry (v161,v162)) (.entry (v554,v553))) (.entry (v366,v354)))))

private def edges7x75 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v48)) (.entry (v442,v6))) (.entry (v244,v192))) (.branch (.branch (.entry (v137,v32)) (.entry (v513,v514))) (.entry (v345,v374)))) (.branch (.branch (.branch (.entry (v110,v84)) (.entry (v485,v325))) (.entry (v293,v294))) (.branch (.branch (.entry (v191,v239)) (.entry (v578,v566))) (.entry (v387,v388)))))

private def edges7x76 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v12,v13)) (.entry (v405,v406))) (.entry (v221,v34))) (.branch (.branch (.entry (v123,v125)) (.entry (v497,v498))) (.entry (v309,v296)))) (.branch (.branch (.branch (.entry (v64,v73)) (.entry (v443,v480))) (.entry (v267,v521))) (.branch (.branch (.entry (v153,v149)) (.entry (v551,v552))) (.entry (v361,v332)))))

private def edges7x77 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v39,v288)) (.entry (v432,v433))) (.entry (v234,v543))) (.branch (.branch (.entry (v127,v172)) (.entry (v510,v355))) (.entry (v340,v341)))) (.branch (.branch (.branch (.entry (v99,v125)) (.entry (v479,v480))) (.entry (v287,v339))) (.branch (.branch (.entry (v190,v177)) (.entry (v570,v571))) (.entry (v377,v378)))))

private def edges7x78 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v26,v285)) (.entry (v428,v427))) (.entry (v224,v206))) (.branch (.branch (.entry (v127,v44)) (.entry (v504,v488))) (.entry (v311,v363)))) (.branch (.branch (.branch (.entry (v78,v62)) (.entry (v461,v209))) (.entry (v285,v280))) (.branch (.branch (.entry (v171,v173)) (.entry (v556,v542))) (.entry (v368,v369)))))

private def edges7x79 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v45,v46)) (.entry (v443,v315))) (.entry (v253,v16))) (.branch (.branch (.entry (v144,v146)) (.entry (v524,v525))) (.entry (v345,v390)))) (.branch (.branch (.branch (.entry (v110,v100)) (.entry (v487,v440))) (.entry (v302,v159))) (.branch (.entry (v198,v200)) (.entry (v394,v396)))))

private def edges3x4 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x64 edges7x65) (.branch edges7x66 edges7x67)) (.branch (.branch edges7x68 edges7x69) (.branch edges7x70 edges7x71))) (.branch (.branch (.branch edges7x72 edges7x73) (.branch edges7x74 edges7x75)) (.branch (.branch edges7x76 edges7x77) (.branch edges7x78 edges7x79))))

private def edges7x80 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v2,v3)) (.entry (v394,v408))) (.entry (v205,v554))) (.branch (.branch (.entry (v114,v115)) (.entry (v487,v493))) (.entry (v305,v270)))) (.branch (.branch (.branch (.entry (v55,v121)) (.entry (v443,v435))) (.entry (v256,v253))) (.branch (.branch (.entry (v152,v129)) (.entry (v532,v533))) (.entry (v351,v352)))))

private def edges7x81 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v32,v33)) (.entry (v429,v407))) (.entry (v225,v232))) (.branch (.branch (.entry (v127,v104)) (.entry (v509,v297))) (.entry (v321,v322)))) (.branch (.branch (.branch (.entry (v82,v0)) (.entry (v462,v458))) (.entry (v286,v263))) (.branch (.branch (.entry (v180,v181)) (.entry (v557,v560))) (.entry (v368,v419)))))

private def edges7x82 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v17,v18)) (.entry (v414,v128))) (.entry (v223,v214))) (.branch (.branch (.entry (v126,v91)) (.entry (v503,v377))) (.entry (v311,v9)))) (.branch (.branch (.branch (.entry (v68,v12)) (.entry (v448,v449))) (.entry (v274,v276))) (.branch (.branch (.entry (v159,v167)) (.entry (v554,v549))) (.entry (v366,v350)))))

private def edges7x83 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v44)) (.entry (v440,v441))) (.entry (v241,v242))) (.branch (.branch (.entry (v135,v32)) (.entry (v510,v546))) (.entry (v345,v182)))) (.branch (.branch (.branch (.entry (v110,v18)) (.entry (v484,v325))) (.entry (v290,v293))) (.branch (.branch (.entry (v191,v38)) (.entry (v578,v253))) (.entry (v385,v418)))))

private def edges7x84 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v11,v12)) (.entry (v401,v402))) (.entry (v217,v218))) (.branch (.branch (.entry (v123,v101)) (.entry (v493,v494))) (.entry (v309,v292)))) (.branch (.branch (.branch (.entry (v62,v63)) (.entry (v443,v476))) (.entry (v267,v373))) (.branch (.branch (.entry (v153,v145)) (.entry (v547,v511))) (.entry (v360,v332)))))

private def edges7x85 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v38,v289)) (.entry (v429,v453))) (.entry (v232,v233))) (.branch (.branch (.entry (v127,v168)) (.entry (v510,v351))) (.entry (v336,v337)))) (.branch (.branch (.branch (.entry (v97,v98)) (.entry (v475,v476))) (.entry (v287,v335))) (.branch (.branch (.entry (v190,v68)) (.entry (v566,v567))) (.entry (v373,v374)))))

private def edges7x86 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v24,v25)) (.entry (v425,v426))) (.entry (v224,v202))) (.branch (.branch (.entry (v126,v119)) (.entry (v503,v528))) (.entry (v311,v326)))) (.branch (.branch (.branch (.entry (v76,v72)) (.entry (v459,v0))) (.entry (v285,v276))) (.branch (.branch (.entry (v169,v170)) (.entry (v556,v538))) (.entry (v368,v14)))))

private def edges7x87 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v107)) (.entry (v443,v64))) (.entry (v250,v251))) (.branch (.branch (.entry (v142,v143)) (.entry (v520,v521))) (.entry (v345,v386)))) (.branch (.branch (.branch (.entry (v110,v96)) (.entry (v487,v403))) (.entry (v301,v159))) (.branch (.branch (.entry (v195,v196)) (.entry (v579,v580))) (.entry (v393,v392)))))

private def edges7x88 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v6,v64)) (.entry (v394,v440))) (.entry (v211,v212))) (.branch (.branch (.entry (v119,v120)) (.entry (v487,v501))) (.entry (v307,v226)))) (.branch (.branch (.branch (.entry (v59,v63)) (.entry (v443,v468))) (.entry (v262,v263))) (.branch (.branch (.entry (v152,v137)) (.entry (v540,v541))) (.entry (v357,v334)))))

private def edges7x89 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v35,v155)) (.entry (v429,v445))) (.entry (v225,v272))) (.branch (.branch (.entry (v127,v160)) (.entry (v509,v507))) (.entry (v328,v329)))) (.branch (.branch (.branch (.entry (v90,v91)) (.entry (v468,v469))) (.entry (v287,v25))) (.branch (.branch (.entry (v185,v187)) (.entry (v559,v560))) (.entry (v368,v427)))))

private def edges7x90 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v21,v22)) (.entry (v418,v419))) (.entry (v224,v194))) (.branch (.branch (.entry (v126,v99)) (.entry (v503,v520))) (.entry (v311,v318)))) (.branch (.branch (.branch (.entry (v72,v37)) (.entry (v454,v455))) (.entry (v281,v282))) (.branch (.branch (.entry (v163,v164)) (.entry (v556,v257))) (.entry (v366,v358)))))

private def edges7x91 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v52)) (.entry (v442,v431))) (.entry (v246,v247))) (.branch (.branch (.entry (v139,v140)) (.entry (v515,v516))) (.entry (v345,v378)))) (.branch (.branch (.branch (.entry (v110,v88)) (.entry (v487,v395))) (.entry (v297,v298))) (.branch (.branch (.entry (v191,v243)) (.entry (v578,v570))) (.entry (v388,v415)))))

private def edges7x92 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v14,v15)) (.entry (v407,v408))) (.entry (v222,v238))) (.branch (.branch (.entry (v126,v83)) (.entry (v501,v450))) (.entry (v309,v300)))) (.branch (.branch (.branch (.entry (v65,v363)) (.entry (v443,v484))) (.entry (v269,v11))) (.branch (.branch (.entry (v154,v155)) (.entry (v553,v463))) (.entry (v362,v367)))))

private def edges7x93 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v40,v104)) (.entry (v434,v435))) (.entry (v236,v237))) (.branch (.branch (.entry (v128,v129)) (.entry (v510,v513))) (.entry (v344,v273)))) (.branch (.branch (.branch (.entry (v103,v20)) (.entry (v481,v482))) (.entry (v287,v343))) (.branch (.branch (.entry (v190,v181)) (.entry (v573,v576))) (.entry (v381,v382)))))

private def edges7x94 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v28,v394)) (.entry (v429,v130))) (.entry (v225,v112))) (.branch (.branch (.entry (v127,v48)) (.entry (v508,v1))) (.entry (v313,v314)))) (.branch (.branch (.branch (.entry (v79,v80)) (.entry (v462,v167))) (.entry (v285,v284))) (.branch (.branch (.entry (v173,v174)) (.entry (v557,v514))) (.entry (v368,v390)))))

private def edges7x95 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v49,v50)) (.entry (v443,v319))) (.entry (v255,v254))) (.branch (.branch (.entry (v147,v148)) (.entry (v528,v383))) (.entry (v346,v23)))) (.branch (.branch (.branch (.entry (v110,v111)) (.entry (v487,v446))) (.entry (v303,v310))) (.branch (.entry (v202,v203)) (.entry (v394,v400)))))

private def edges3x5 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x80 edges7x81) (.branch edges7x82 edges7x83)) (.branch (.branch edges7x84 edges7x85) (.branch edges7x86 edges7x87))) (.branch (.branch (.branch edges7x88 edges7x89) (.branch edges7x90 edges7x91)) (.branch (.branch edges7x92 edges7x93) (.branch edges7x94 edges7x95))))

private def edges7x96 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v0,v60)) (.entry (v394,v406))) (.entry (v205,v442))) (.branch (.branch (.entry (v113,v114)) (.entry (v487,v491))) (.entry (v304,v308)))) (.branch (.branch (.branch (.entry (v55,v56)) (.entry (v443,v364))) (.entry (v256,v251))) (.branch (.branch (.entry (v152,v31)) (.entry (v530,v529))) (.entry (v349,v350)))))

private def edges7x97 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v30,v31)) (.entry (v429,v208))) (.entry (v225,v230))) (.branch (.branch (.entry (v127,v54)) (.entry (v509,v295))) (.entry (v319,v320)))) (.branch (.branch (.branch (.entry (v80,v82)) (.entry (v462,v456))) (.entry (v286,v261))) (.branch (.branch (.entry (v178,v179)) (.entry (v557,v558))) (.entry (v368,v417)))))

private def edges7x98 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v16,v225)) (.entry (v412,v414))) (.entry (v223,v212))) (.branch (.branch (.entry (v126,v89)) (.entry (v503,v375))) (.entry (v310,v157)))) (.branch (.branch (.branch (.entry (v66,v365)) (.entry (v446,v448))) (.entry (v273,v276))) (.branch (.branch (.entry (v159,v160)) (.entry (v554,v433))) (.entry (v366,v348)))))

private def edges7x99 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v42,v82)) (.entry (v438,v64))) (.entry (v240,v241))) (.branch (.branch (.entry (v133,v134)) (.entry (v510,v544))) (.entry (v345,v180)))) (.branch (.branch (.branch (.entry (v108,v109)) (.entry (v483,v326))) (.entry (v289,v293))) (.branch (.branch (.entry (v190,v187)) (.entry (v577,v304))) (.entry (v384,v421)))))

private def edges7x100 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v9,v329)) (.entry (v399,v400))) (.entry (v215,v217))) (.branch (.branch (.entry (v123,v21)) (.entry (v491,v492))) (.entry (v309,v290)))) (.branch (.branch (.branch (.entry (v61,v62)) (.entry (v443,v474))) (.entry (v267,v268))) (.branch (.branch (.entry (v153,v143)) (.entry (v545,v546))) (.entry (v359,v333)))))

private def edges7x101 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v37,v222)) (.entry (v429,v451))) (.entry (v230,v231))) (.branch (.branch (.entry (v127,v166)) (.entry (v510,v349))) (.entry (v334,v335)))) (.branch (.branch (.branch (.entry (v96,v97)) (.entry (v473,v474))) (.entry (v287,v333))) (.branch (.branch (.entry (v189,v155)) (.entry (v564,v565))) (.entry (v372,v246)))))

private def edges7x102 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v23,v287)) (.entry (v423,v424))) (.entry (v224,v200))) (.branch (.branch (.entry (v126,v117)) (.entry (v503,v526))) (.entry (v311,v324)))) (.branch (.branch (.branch (.entry (v75,v69)) (.entry (v457,v459))) (.entry (v285,v274))) (.branch (.branch (.entry (v168,v169)) (.entry (v556,v536))) (.entry (v367,v23)))))

private def edges7x103 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v105)) (.entry (v442,v437))) (.entry (v249,v564))) (.branch (.branch (.entry (v140,v142)) (.entry (v518,v520))) (.entry (v345,v384)))) (.branch (.branch (.branch (.entry (v110,v94)) (.entry (v487,v401))) (.entry (v300,v455))) (.branch (.branch (.entry (v193,v38)) (.entry (v578,v576))) (.entry (v391,v390)))))

private def edges7x104 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v5,v6)) (.entry (v394,v414))) (.entry (v209,v210))) (.branch (.branch (.entry (v118,v119)) (.entry (v487,v499))) (.entry (v306,v226)))) (.branch (.branch (.branch (.entry (v59,v1)) (.entry (v443,v466))) (.entry (v260,v261))) (.branch (.branch (.entry (v152,v135)) (.entry (v538,v539))) (.entry (v356,v336)))))

private def edges7x105 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v34,v153)) (.entry (v429,v414))) (.entry (v225,v270))) (.branch (.branch (.entry (v127,v158)) (.entry (v509,v505))) (.entry (v326,v328)))) (.branch (.branch (.branch (.entry (v88,v89)) (.entry (v466,v467))) (.entry (v286,v269))) (.branch (.branch (.entry (v184,v187)) (.entry (v557,v581))) (.entry (v368,v425)))))

private def edges7x106 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v19,v20)) (.entry (v416,v418))) (.entry (v223,v220))) (.branch (.branch (.entry (v126,v97)) (.entry (v503,v518))) (.entry (v311,v316)))) (.branch (.branch (.branch (.entry (v70,v76)) (.entry (v453,v210))) (.entry (v279,v280))) (.branch (.branch (.entry (v162,v163)) (.entry (v555,v433))) (.entry (v366,v356)))))

private def edges7x107 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v50)) (.entry (v442,v207))) (.entry (v245,v192))) (.branch (.branch (.entry (v138,v148)) (.entry (v514,v515))) (.entry (v345,v376)))) (.branch (.branch (.branch (.entry (v110,v86)) (.entry (v486,v323))) (.entry (v295,v296))) (.branch (.branch (.entry (v191,v241)) (.entry (v578,v568))) (.entry (v388,v368)))))

private def edges7x108 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v13,v14)) (.entry (v405,v444))) (.entry (v222,v38))) (.branch (.branch (.entry (v125,v124)) (.entry (v499,v500))) (.entry (v309,v298)))) (.branch (.branch (.branch (.entry (v65,v8)) (.entry (v443,v482))) (.entry (v267,v531))) (.branch (.branch (.entry (v153,v151)) (.entry (v552,v465))) (.entry (v362,v330)))))

private def edges7x109 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v40,v41)) (.entry (v433,v443))) (.entry (v234,v579))) (.branch (.branch (.entry (v127,v174)) (.entry (v510,v511))) (.entry (v342,v343)))) (.branch (.branch (.branch (.entry (v101,v102)) (.entry (v481,v328))) (.entry (v287,v341))) (.branch (.branch (.entry (v190,v179)) (.entry (v572,v573))) (.entry (v379,v380)))))

private def edges7x110 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v27,v284)) (.entry (v429,v33))) (.entry (v225,v17))) (.branch (.branch (.entry (v127,v46)) (.entry (v506,v507))) (.entry (v311,v365)))) (.branch (.branch (.branch (.entry (v79,v42)) (.entry (v462,v80))) (.entry (v285,v282))) (.branch (.branch (.entry (v173,v80)) (.entry (v557,v512))) (.entry (v368,v371)))))

private def edges7x111 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v47,v48)) (.entry (v443,v317))) (.entry (v254,v241))) (.branch (.branch (.entry (v146,v147)) (.entry (v526,v527))) (.entry (v345,v392)))) (.branch (.branch (.branch (.entry (v110,v102)) (.entry (v487,v444))) (.entry (v303,v157))) (.branch (.entry (v200,v201)) (.entry (v394,v398)))))

private def edges3x6 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x96 edges7x97) (.branch edges7x98 edges7x99)) (.branch (.branch edges7x100 edges7x101) (.branch edges7x102 edges7x103))) (.branch (.branch (.branch edges7x104 edges7x105) (.branch edges7x106 edges7x107)) (.branch (.branch edges7x108 edges7x109) (.branch edges7x110 edges7x111))))

private def edges7x112 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v3,v194)) (.entry (v394,v410))) (.entry (v207,v4))) (.branch (.branch (.entry (v115,v116)) (.entry (v487,v495))) (.entry (v305,v272)))) (.branch (.branch (.branch (.entry (v57,v58)) (.entry (v443,v437))) (.entry (v257,v258))) (.branch (.branch (.entry (v152,v131)) (.entry (v534,v535))) (.entry (v353,v354)))))

private def edges7x113 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v33,v208)) (.entry (v429,v409))) (.entry (v225,v234))) (.branch (.branch (.entry (v127,v107)) (.entry (v509,v299))) (.entry (v323,v324)))) (.branch (.branch (.branch (.entry (v84,v85)) (.entry (v462,v460))) (.entry (v286,v265))) (.branch (.branch (.entry (v182,v183)) (.entry (v557,v562))) (.entry (v368,v421)))))

private def edges7x114 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v17,v110)) (.entry (v415,v416))) (.entry (v223,v216))) (.branch (.branch (.entry (v126,v93)) (.entry (v503,v379))) (.entry (v311,v312)))) (.branch (.branch (.branch (.entry (v68,v75)) (.entry (v450,v451))) (.entry (v276,v277))) (.branch (.branch (.entry (v160,v164)) (.entry (v554,v551))) (.entry (v366,v352)))))

private def edges7x115 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v46)) (.entry (v442,v4))) (.entry (v242,v244))) (.branch (.branch (.entry (v136,v32)) (.entry (v511,v512))) (.entry (v345,v269)))) (.branch (.branch (.branch (.entry (v110,v20)) (.entry (v484,v485))) (.entry (v291,v293))) (.branch (.branch (.entry (v191,v193)) (.entry (v578,v564))) (.entry (v386,v387)))))

private def edges7x116 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v11,v175)) (.entry (v403,v404))) (.entry (v219,v220))) (.branch (.branch (.entry (v123,v103)) (.entry (v495,v496))) (.entry (v309,v294)))) (.branch (.branch (.branch (.entry (v64,v7)) (.entry (v443,v478))) (.entry (v267,v518))) (.branch (.branch (.entry (v153,v147)) (.entry (v549,v550))) (.entry (v360,v361)))))

private def edges7x117 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v38,v509)) (.entry (v430,v431))) (.entry (v234,v235))) (.branch (.branch (.entry (v127,v170)) (.entry (v510,v353))) (.entry (v338,v339)))) (.branch (.branch (.branch (.entry (v99,v100)) (.entry (v477,v478))) (.entry (v287,v337))) (.branch (.branch (.entry (v190,v175)) (.entry (v568,v569))) (.entry (v375,v376)))))

private def edges7x118 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v26,v27)) (.entry (v427,v416))) (.entry (v224,v204))) (.branch (.branch (.entry (v126,v124)) (.entry (v503,v530))) (.entry (v311,v328)))) (.branch (.branch (.branch (.entry (v77,v59)) (.entry (v460,v0))) (.entry (v285,v278))) (.branch (.branch (.entry (v170,v173)) (.entry (v556,v540))) (.entry (v368,v187)))))

private def edges7x119 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v109)) (.entry (v443,v313))) (.entry (v251,v253))) (.branch (.branch (.entry (v143,v144)) (.entry (v522,v523))) (.entry (v345,v388)))) (.branch (.branch (.branch (.entry (v110,v98)) (.entry (v487,v405))) (.entry (v301,v302))) (.branch (.branch (.entry (v197,v198)) (.entry (v581,v558))) (.entry (v394,v128)))))

private def edges7x120 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v7,v65)) (.entry (v395,v396))) (.entry (v212,v213))) (.branch (.branch (.entry (v121,v80)) (.entry (v487,v504))) (.entry (v307,v306)))) (.branch (.branch (.branch (.entry (v60,v61)) (.entry (v443,v470))) (.entry (v263,v264))) (.branch (.branch (.entry (v153,v139)) (.entry (v542,v257))) (.entry (v357,v358)))))

private def edges7x121 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v36,v37)) (.entry (v429,v447))) (.entry (v227,v228))) (.branch (.branch (.entry (v127,v162)) (.entry (v510,v235))) (.entry (v330,v331)))) (.branch (.branch (.branch (.entry (v92,v93)) (.entry (v470,v471))) (.entry (v287,v273))) (.branch (.branch (.entry (v187,v188)) (.entry (v561,v562))) (.entry (v369,v370)))))

private def edges7x122 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v22,v23)) (.entry (v419,v421))) (.entry (v224,v196))) (.branch (.branch (.entry (v126,v113)) (.entry (v503,v522))) (.entry (v311,v320)))) (.branch (.branch (.branch (.entry (v73,v65)) (.entry (v456,v0))) (.entry (v283,v284))) (.branch (.branch (.entry (v164,v166)) (.entry (v556,v532))) (.entry (v366,v360)))))

private def edges7x123 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v43,v54)) (.entry (v442,v433))) (.entry (v247,v248))) (.branch (.branch (.entry (v139,v144)) (.entry (v516,v517))) (.entry (v345,v380)))) (.branch (.branch (.branch (.entry (v110,v90)) (.entry (v487,v397))) (.entry (v299,v300))) (.branch (.branch (.entry (v191,v245)) (.entry (v578,v572))) (.entry (v389,v182)))))

private def edges7x124 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v14,v372)) (.entry (v409,v410))) (.entry (v223,v34))) (.branch (.branch (.entry (v126,v85)) (.entry (v502,v449))) (.entry (v309,v302)))) (.branch (.branch (.branch (.entry (v66,v67)) (.entry (v443,v486))) (.entry (v270,v271))) (.branch (.branch (.entry (v155,v156)) (.entry (v553,v555))) (.entry (v364,v312)))))

private def edges7x125 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v40,v157)) (.entry (v436,v437))) (.entry (v237,v347))) (.branch (.branch (.entry (v129,v130)) (.entry (v510,v515))) (.entry (v345,v176)))) (.branch (.branch (.branch (.entry (v104,v106)) (.entry (v481,v556))) (.entry (v288,v40))) (.branch (.branch (.entry (v190,v183)) (.entry (v574,v576))) (.entry (v383,v384)))))

private def edges7x126 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v28,v487)) (.entry (v429,v132))) (.entry (v225,v226))) (.branch (.branch (.entry (v127,v50)) (.entry (v509,v1))) (.entry (v315,v316)))) (.branch (.branch (.branch (.entry (v79,v82)) (.entry (v462,v170))) (.entry (v286,v11))) (.branch (.branch (.entry (v174,v121)) (.entry (v557,v544))) (.entry (v368,v392)))))

private def edges7x127 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch (.entry (v51,v52)) (.entry (v443,v321))) (.entry (v256,v247))) (.branch (.branch (.entry (v149,v150)) (.entry (v528,v530))) (.entry (v346,v366)))) (.branch (.branch (.branch (.entry (v112,v113)) (.entry (v487,v449))) (.entry (v304,v227))) (.branch (.entry (v203,v204)) (.entry (v394,v402)))))

private def edges3x7 : Table (Vertex × Vertex) := (.branch (.branch (.branch (.branch edges7x112 edges7x113) (.branch edges7x114 edges7x115)) (.branch (.branch edges7x116 edges7x117) (.branch edges7x118 edges7x119))) (.branch (.branch (.branch edges7x120 edges7x121) (.branch edges7x122 edges7x123)) (.branch (.branch edges7x124 edges7x125) (.branch edges7x126 edges7x127))))

def geometry : Geometry := ((.branch (.branch (.branch edges3x0 edges3x1) (.branch edges3x2 edges3x3)) (.branch (.branch edges3x4 edges3x5) (.branch edges3x6 edges3x7))) : Table (Vertex × Vertex)).lookup

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjection.Spatial
