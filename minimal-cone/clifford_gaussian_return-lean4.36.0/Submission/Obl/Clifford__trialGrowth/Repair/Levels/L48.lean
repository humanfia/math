import Submission.Obl.Clifford__trialGrowth.Repair.Charges
import Submission.Obl.Clifford__trialGrowth.Rounded
import Submission.Obl.Clifford__trialGrowth.Repair.Levels.L28

/-! ## Degree 48 projection of the fixed table

The rows are rounded after exact orthogonal projection onto Laurent
coefficients of polynomials divisible by the required radial power.
Projection quality is checked directly against the input table.
-/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High.Level48

def row0 : List ℤ := [Int.ofNat 59315050432196962, Int.negSucc 14126333086599315, Int.ofNat 3588213702058984,
  Int.negSucc 828930051680245, Int.ofNat 199396234965714, Int.negSucc 38422153558126,
  Int.negSucc 2759084100109, Int.ofNat 7249953552803, Int.negSucc 5127459999896,
  Int.ofNat 3107217065106, Int.negSucc 1585876966612, Int.ofNat 682475418818,
  Int.negSucc 264253621854, Int.ofNat 76994162749, Int.ofNat 615288499,
  Int.negSucc 20306178038, Int.ofNat 20342684063, Int.negSucc 16431051654,
  Int.ofNat 11069207201, Int.negSucc 6473305455, Int.ofNat 3784383612,
  Int.negSucc 2193831254, Int.ofNat 1117657308, Int.negSucc 535047573,
  Int.ofNat 282419132, Int.negSucc 139679658, Int.ofNat 53407210,
  Int.negSucc 21897907, Int.ofNat 12345865, Int.negSucc 4383014,
  Int.ofNat 354218, Int.negSucc 446390, Int.ofNat 544034,
  Int.negSucc 18284, Int.negSucc 57319, Int.negSucc 107147,
  Int.ofNat 80329, Int.negSucc 7594, Int.ofNat 16427,
  Int.negSucc 27765, Int.ofNat 11112, Int.negSucc 2139,
  Int.ofNat 4546, Int.negSucc 3727, Int.ofNat 705,
  Int.negSucc 243, Int.ofNat 660, Int.negSucc 293,
  Int.negSucc 34]

def row1 : List ℤ := [Int.negSucc 38624371600667832, Int.ofNat 33101483441417338, Int.negSucc 23349977465761244,
  Int.ofNat 14335221617564735, Int.negSucc 7965278887244056, Int.ofNat 4133029758213011,
  Int.negSucc 2036221101645472, Int.ofNat 954850107357329, Int.negSucc 425390106870755,
  Int.ofNat 179425612244662, Int.negSucc 70812121816880, Int.ofNat 25537103027287,
  Int.negSucc 8078635378513, Int.ofNat 2025508300569, Int.negSucc 263585365907,
  Int.negSucc 59789296179, Int.ofNat 12965425185, Int.ofNat 62091484510,
  Int.negSucc 97817748849, Int.ofNat 99771232098, Int.negSucc 83003745943,
  Int.ofNat 61019642409, Int.negSucc 41634861379, Int.ofNat 26876913153,
  Int.negSucc 16445963811, Int.ofNat 9636457860, Int.negSucc 5485099553,
  Int.ofNat 3027261004, Int.negSucc 1608995636, Int.ofNat 832940447,
  Int.negSucc 424694099, Int.ofNat 210276325, Int.negSucc 100548269,
  Int.ofNat 47955189, Int.negSucc 23038099, Int.ofNat 10748320,
  Int.negSucc 5007221, Int.ofNat 2538125, Int.negSucc 1330859,
  Int.ofNat 667688, Int.negSucc 355812, Int.ofNat 207302,
  Int.negSucc 108339, Int.ofNat 48878, Int.negSucc 23464,
  Int.ofNat 10928, Int.negSucc 2854]

def row2 : List ℤ := [Int.ofNat 114650096617492270, Int.negSucc 111055873516961518, Int.ofNat 100126204755582004,
  Int.negSucc 83237078770368007, Int.ofNat 63759753256466453, Int.negSucc 45321753703764256,
  Int.ofNat 30197199056775485, Int.negSucc 19033679159949610, Int.ofNat 11427820944941302,
  Int.negSucc 6567821964529332, Int.ofNat 3626058704719356, Int.negSucc 1927526067745424,
  Int.ofNat 987775184476826, Int.negSucc 488382855804576, Int.ofNat 233184089956674,
  Int.negSucc 107686269484333, Int.ofNat 48309227570238, Int.negSucc 21293915006207,
  Int.ofNat 9444691625197, Int.negSucc 4388007144130, Int.ofNat 2243180969642,
  Int.negSucc 1296498706645, Int.ofNat 829031829529, Int.negSucc 558449185363,
  Int.ofNat 380354404923, Int.negSucc 255602738639, Int.ofNat 167372245287,
  Int.negSucc 106319267996, Int.ofNat 65489920345, Int.negSucc 39107791592,
  Int.ofNat 22624664718, Int.negSucc 12680697034, Int.ofNat 6883027377,
  Int.negSucc 3608088577, Int.ofNat 1818820144, Int.negSucc 877949831,
  Int.ofNat 402926449, Int.negSucc 173427474, Int.ofNat 68723898,
  Int.negSucc 24499158, Int.ofNat 7503870, Int.negSucc 1756714,
  Int.ofNat 219646, Int.ofNat 18018, Int.negSucc 8712]

def row3 : List ℤ := [Int.negSucc 588048707583479021, Int.ofNat 575216451806968813, Int.negSucc 538666946548629173,
  Int.ofNat 483091546901951563, Int.negSucc 414426551911178869, Int.ofNat 339428622076147819,
  Int.negSucc 265179125406582418, Int.ofNat 197787977331257530, Int.negSucc 141154022492151392,
  Int.ofNat 96652084433661092, Int.negSucc 63671098192181247, Int.ofNat 40456022310226523,
  Int.negSucc 24848343063747257, Int.ofNat 14780521943092663, Int.negSucc 8527459351929935,
  Int.ofNat 4778026798672748, Int.negSucc 2603079099143806, Int.ofNat 1380565957798028,
  Int.negSucc 713860759096490, Int.ofNat 360696804428026, Int.negSucc 178735689284493,
  Int.ofNat 87358928238719, Int.negSucc 42485507107373, Int.ofNat 20812628028110,
  Int.negSucc 10418629313211, Int.ofNat 5397801452510, Int.negSucc 2911252930118,
  Int.ofNat 1627174793459, Int.negSucc 929846905232, Int.ofNat 533969850326,
  Int.negSucc 303155970241, Int.ofNat 167851095806, Int.negSucc 89621404175,
  Int.ofNat 45707943507, Int.negSucc 22067190368, Int.ofNat 9982818919,
  Int.negSucc 4178024119, Int.ofNat 1591335455, Int.negSucc 539071715,
  Int.ofNat 156528748, Int.negSucc 36500826, Int.ofNat 6039108,
  Int.negSucc 527042]

def row4 : List ℤ := [Int.ofNat 3687516226356976078, Int.negSucc 3630112340021352369, Int.ofNat 3462961665586470501,
  Int.negSucc 3200840584588506662, Int.ofNat 2866348070751508953, Int.negSucc 2486354076012208948,
  Int.ofNat 2088289002247177670, Int.negSucc 1697409187747068229, Int.ofNat 1334755762562551550,
  Int.negSucc 1015453732389561342, Int.ofNat 747770186549356566, Int.negSucc 533416214071545778,
  Int.ofNat 368951482744395056, Int.negSucc 247695220198646717, Int.ofNat 161561032474796347,
  Int.negSucc 102471759221282027, Int.ofNat 63245445496071003, Int.negSucc 38004714844231304,
  Int.ofNat 22241183221955975, Int.negSucc 12676768266978432, Int.ofNat 7035301357569789,
  Int.negSucc 3799551984340360, Int.ofNat 1995006219132612, Int.negSucc 1016966993447340,
  Int.ofNat 502307976949962, Int.negSucc 239766876795003, Int.ofNat 110215234886361,
  Int.negSucc 48563293829209, Int.ofNat 20384563397553, Int.negSucc 8083297430461,
  Int.ofNat 2992938218912, Int.negSucc 1017165669030, Int.ofNat 308807200373,
  Int.negSucc 79715539227, Int.ofNat 15556024791, Int.negSucc 1301817375,
  Int.negSucc 548096916, Int.ofNat 312115151, Int.negSucc 84157066,
  Int.ofNat 13004988, Int.negSucc 912924]

def row5 : List ℤ := [Int.negSucc 24411872812092486070, Int.ofNat 24108245826146067807, Int.negSucc 23219174063950178679,
  Int.ofNat 21807499723809297289, Int.negSucc 19970029285948080565, Int.ofNat 17827160137644989133,
  Int.negSucc 15510210360578271302, Int.ofNat 13148140695490617373, Int.negSucc 10856060003615875177,
  Int.ofNat 8727126863770902600, Int.negSucc 6828023223969230464, Int.ofNat 5197609669280502756,
  Int.negSucc 3848521153154765158, Int.ofNat 2771356407222219942, Int.negSucc 1940618359241699890,
  Int.ofNat 1321209252676572012, Int.negSucc 874363407279901002, Int.ofNat 562282054823381347,
  Int.negSucc 351186286552675540, Int.ofNat 212876176676980434, Int.negSucc 125110484383658674,
  Int.ofNat 71198920327109699, Int.negSucc 39169195617353576, Int.ofNat 20787530468258339,
  Int.negSucc 10615230186163141, Int.ofNat 5199384980530021, Int.negSucc 2433292038535570,
  Int.ofNat 1082949933156750, Int.negSucc 455703353779588, Int.ofNat 180014917235756,
  Int.negSucc 66160272068458, Int.ofNat 22366446234674, Int.negSucc 6852653246550,
  Int.ofNat 1865205330852, Int.negSucc 438656480345, Int.ofNat 85567591645,
  Int.negSucc 12974355635, Int.ofNat 1358565029, Int.negSucc 73662717]

def row6 : List ℤ := [Int.ofNat 86145199803970037382, Int.negSucc 85141951060092336359, Int.ofNat 82198669671018128155,
  Int.negSucc 77507734428989053490, Int.ofNat 71367383930511857557, Int.negSucc 64151584441125701603,
  Int.ofNat 56274111861547139017, Int.negSucc 48151236428289266159, Int.ofNat 40167018850232343631,
  Int.negSucc 32645088185599955100, Int.ofNat 25830081810547258611, Int.negSucc 19879996221374263780,
  Int.ofNat 14868474125277709452, Int.negSucc 10794811194207815276, Int.ofNat 7599214022378398591,
  Int.negSucc 5180851269299157444, Int.ofNat 3416232799779854425, Int.negSucc 2175665826886929427,
  Int.ofNat 1336142072188506587, Int.negSucc 789874400908472699, Int.ofNat 448564504726279613,
  Int.negSucc 244134069494282278, Int.ofNat 126989657902452807, Int.negSucc 62925692093287427,
  Int.ofNat 29588446760057608, Int.negSucc 13141064334801279, Int.ofNat 5481610544609059,
  Int.negSucc 2132854851171710, Int.ofNat 767484322605817, Int.negSucc 252651362423963,
  Int.ofNat 75024610212213, Int.negSucc 19720549566020, Int.ofNat 4468827563319,
  Int.negSucc 839474011662, Int.ofNat 122720948530, Int.negSucc 12421779620,
  Int.ofNat 653245325]

def row7 : List ℤ := [Int.ofNat 82871423517147196837, Int.negSucc 81771710357917914998, Int.ofNat 78555380069404877133,
  Int.negSucc 73460928718239235956, Int.ofNat 66854508027292669457, Int.negSucc 59188484756497928763,
  Int.ofNat 50952799885226245112, Int.negSucc 42625627028295320912, Int.ofNat 34629633829112606742,
  Int.negSucc 27299437216240823571, Int.ofNat 20863813292209693488, Int.negSucc 15443028601592956098,
  Int.ofNat 11058845355840495386, Int.negSucc 7653449349040292436, Int.ofNat 5113357433092102457,
  Int.negSucc 3294440458618335897, Int.ofNat 2044477974682679187, Int.negSucc 1220532146840686277,
  Int.ofNat 699879859687009290, Int.negSucc 384766663142442873, Int.ofNat 202328158022065136,
  Int.negSucc 101464401273349741, Int.ofNat 48343402580480324, Int.negSucc 21780140305080261,
  Int.ofNat 9223059951560564, Int.negSucc 3643233927582067, Int.ofNat 1329609377769950,
  Int.negSucc 442839543438490, Int.ofNat 132466023811408, Int.negSucc 34836358623950,
  Int.ofNat 7820952353924, Int.negSucc 1436473425207, Int.ofNat 201921619628,
  Int.negSucc 19263273649, Int.ofNat 933165452]

def row8 : List ℤ := [Int.ofNat 299956490554622043739, Int.negSucc 295313748500794635051, Int.ofNat 281794842127722942526,
  Int.negSucc 260570512154853915002, Int.ofNat 233412181605861228651, Int.negSucc 202457449827014020029,
  Int.ofNat 169943024031464432688, Int.negSucc 137949086245627427806, Int.ofNat 108193797911384379087,
  Int.negSucc 81904357515131837536, Int.ofNat 59774073008748909353, Int.negSucc 41997683374748421135,
  Int.ofNat 28364457582904582043, Int.negSucc 18382768226773950413, Int.ofNat 11410213562736020700,
  Int.negSucc 6768112371400269780, Int.ofNat 3826725217837714203, Int.negSucc 2056232962406933842,
  Int.ofNat 1046280101149167405, Int.negSucc 501962146821124021, Int.ofNat 225856587227802940,
  Int.negSucc 94682532792369752, Int.ofNat 36676031599448770, Int.negSucc 12988669407247768,
  Int.ofNat 4147464937784919, Int.negSucc 1171832699631720, Int.ofNat 285242720106715,
  Int.negSucc 57426814901253, Int.ofNat 8908863368937, Int.negSucc 907704003731,
  Int.ofNat 26656304058, Int.ofNat 6889662677, Int.negSucc 781108269]

def row9 : List ℤ := [Int.negSucc 1214556868120506809496, Int.ofNat 1194522536359289783078, Int.negSucc 1136312985411953688099,
  Int.ofNat 1045323616611734592857, Int.negSucc 929654077418021353233, Int.ofNat 798955541759283270569,
  Int.negSucc 663143724253796730669, Int.ofNat 531208724368078379910, Int.negSucc 410311023770635633962,
  Int.ofNat 305274790712379240925, Int.negSucc 218498576647815351168, Int.ofNat 150222002449837079117,
  Int.negSucc 99031631435672594279, Int.ofNat 62468425359895302663, Int.negSucc 37612063821807241537,
  Int.ofNat 21554024818975319306, Int.negSucc 11716891777604329050, Int.ofNat 6018448148922630027,
  Int.negSucc 2907745950054044363, Int.ofNat 1314245806421581045, Int.negSucc 552119179432985364,
  Int.ofNat 213902632119767689, Int.negSucc 75687688906522533, Int.ofNat 24164670536742052,
  Int.negSucc 6853208311040291, Int.ofNat 1691145148276371, Int.negSucc 352936029861786,
  Int.ofNat 59776067943585, Int.negSucc 7698685666370, Int.ofNat 669840487306,
  Int.negSucc 29515050580]

def row10 : List ℤ := [Int.negSucc 1777279165762431577716, Int.ofNat 1740501554124277048900, Int.negSucc 1634524479665900730019,
  Int.ofNat 1471594419446873086158, Int.negSucc 1269592727836683163470, Int.ofNat 1048901184517590678029,
  Int.negSucc 829126928333312978286, Int.ofNat 626391472080638592383, Int.negSucc 451667976365415646014,
  Int.ofNat 310330427222283458320, Int.negSucc 202766037263111960997, Int.ofNat 125686308644175503306,
  Int.negSucc 73695611650782650590, Int.ofNat 40731247951523953675, Int.negSucc 21129339421228660818,
  Int.ofNat 10233862269282408790, Int.negSucc 4598100892003453517, Int.ofNat 1901016466049668568,
  Int.negSucc 715758263682906984, Int.ofNat 242098538968115141, Int.negSucc 72190687979384209,
  Int.ofNat 18455268987875440, Int.negSucc 3861610855515822, Int.ofNat 600999319998322,
  Int.negSucc 50193949679363, Int.negSucc 4361593070229, Int.ofNat 2210110660277,
  Int.negSucc 333046382701, Int.ofNat 20684250959]

def row11 : List ℤ := [Int.ofNat 7836250084561856798716, Int.negSucc 7658645620877657649624, Int.ofNat 7148862779931472919641,
  Int.negSucc 6371242210527105358582, Int.ofNat 5418492805907361434762, Int.negSucc 4394047069539084617745,
  Int.ofNat 3394220499820421074059, Int.negSucc 2494281058573967607691, Int.ofNat 1740977036360097950126,
  Int.negSucc 1151997471521837967198, Int.ofNat 720985270266356281510, Int.negSucc 425633964924653024782,
  Int.ofNat 236255744943922768506, Int.negSucc 122831162607426523773, Int.ofNat 59545366402174961490,
  Int.negSucc 26770133868645247322, Int.ofNat 11088784543775445443, Int.negSucc 4198529653333109764,
  Int.ofNat 1438898423226423485, Int.negSucc 440898232789571958, Int.ofNat 118899131258567684,
  Int.negSucc 27640328307943752, Int.ofNat 5384012077603571, Int.negSucc 843380925913683,
  Int.ofNat 99574215348216, Int.negSucc 7874301458542, Int.ofNat 312746757218]

def row12 : List ℤ := [Int.negSucc 5866591670435793135926, Int.ofNat 5717104281615620606454, Int.negSucc 5290417836964364834448,
  Int.ofNat 4646816984532490553391, Int.negSucc 3871528188354530357226, Int.ofNat 3056716611122601271828,
  Int.negSucc 2284147764118111264089, Int.ofNat 1612844882010960056202, Int.negSucc 1073986097279260860516,
  Int.ofNat 672809369985166165483, Int.negSucc 395368035922551613854, Int.ofNat 217165875931546560439,
  Int.negSucc 111020513280185974408, Int.ofNat 52550423529756880761, Int.negSucc 22884720863294662490,
  Int.ofNat 9097131206691783486, Int.negSucc 3269009955349174704, Int.ofNat 1048932148076214137,
  Int.negSucc 295843753723064218, Int.ofNat 71840384125821592, Int.negSucc 14600657630336804,
  Int.ofNat 2383888662017776, Int.negSucc 293117882423353, Int.ofNat 24126176284940,
  Int.negSucc 997093208770]

def row13 : List ℤ := [Int.ofNat 1988685619530898519822, Int.negSucc 1936207270410396404328, Int.ofNat 1786524830563634076686,
  Int.negSucc 1561121548611280685837, Int.ofNat 1290412788903701098223, Int.negSucc 1007316733378344291611,
  Int.ofNat 740977551097785346021, Int.negSucc 512221623885017582319, Int.ofNat 331639015086066217659,
  Int.negSucc 200290527120151306353, Int.ofNat 112283573218411627634, Int.negSucc 58087717560407728542,
  Int.ofNat 27536485179708253848, Int.negSucc 11860679455494409081, Int.ofNat 4594300493159908944,
  Int.negSucc 1580269869641938977, Int.ofNat 475013232450304765, Int.negSucc 122213062676496000,
  Int.ofNat 26164139167559640, Int.negSucc 4474776588876239, Int.ofNat 573285552922876,
  Int.negSucc 48921642554431, Int.ofNat 2086555659840]

def row14 : List ℤ := [Int.negSucc 1847980421597241885455, Int.ofNat 1789129650949226922700, Int.negSucc 1623099918116393375735,
  Int.ofNat 1378527904725250230340, Int.negSucc 1094437130451164456525, Int.ofNat 810449492502318901025,
  Int.negSucc 558177592480076564152, Int.ofNat 356245305371819122377, Int.negSucc 209750371016182476504,
  Int.ofNat 113305727268689087087, Int.negSucc 55784000444684293844, Int.ofNat 24829714577314295844,
  Int.negSucc 9893509581851296417, Int.ofNat 3485954170967222325, Int.negSucc 1069365403263580216,
  Int.ofNat 279840065372225980, Int.negSucc 60753258722233734, Int.ofNat 10508563562993498,
  Int.negSucc 1358338887420286, Int.ofNat 116696022330717, Int.negSucc 5000696700835]

def row15 : List ℤ := [Int.ofNat 1287394804591837929794, Int.negSucc 1236420215820813847451, Int.ofNat 1094903094291380875508,
  Int.negSucc 893049523621365204579, Int.ofNat 669691822424794829391, Int.negSucc 460503265366210045184,
  Int.ofNat 289346837110192697779, Int.negSucc 165370984463178077446, Int.ofNat 85478631506930448619,
  Int.negSucc 39671496159876281704, Int.ofNat 16382487087061636936, Int.negSucc 5950511852698790361,
  Int.ofNat 1872957659821158339, Int.negSucc 500839435056113781, Int.ofNat 110708157481509163,
  Int.negSucc 19435349029940007, Int.ofNat 2542517840924965, Int.negSucc 220499289703569,
  Int.ofNat 9516094958607]

def row16 : List ℤ := [Int.negSucc 269022524379343035294, Int.ofNat 256108772023536065366, Int.negSucc 220865959026380540696,
  Int.ofNat 172299643600580086039, Int.negSucc 121292751724721320652, Int.ofNat 76778435708962318040,
  Int.negSucc 43491034128109108263, Int.ofNat 21905391531277500803, Int.negSucc 9729564985956188751,
  Int.ofNat 3769962910900851154, Int.negSucc 1256317890657563343, Int.ofNat 353219452911469306,
  Int.negSucc 81569187779902639, Int.ofNat 14872355028635093, Int.negSucc 2009658084309031,
  Int.ofNat 179114696696135, Int.negSucc 7906533171866]

def row17 : List ℤ := [Int.negSucc 411093977668506070, Int.ofNat 419919197975671923, Int.negSucc 432865498213051977,
  Int.ofNat 421696858031618052, Int.negSucc 368522579316551938, Int.ofNat 280403418723914271,
  Int.negSucc 182706507697346838, Int.ofNat 100739018261334122, Int.negSucc 46418326816982176,
  Int.ofNat 17581335583226004, Int.negSucc 5343768732643916, Int.ofNat 1256139454304966,
  Int.negSucc 214851872826696, Int.ofNat 23845111867757, Int.negSucc 1291658282012]

def row18 : List ℤ := [Int.ofNat 912094725908824888, Int.negSucc 850743626011071017, Int.ofNat 689652263016342834,
  Int.negSucc 484355561694144187, Int.ofNat 293083758008246454, Int.negSucc 151511825022389698,
  Int.ofNat 66104632272048923, Int.negSucc 23921078187380545, Int.ofNat 7000294275142845,
  Int.negSucc 1594620078345870, Int.ofNat 265722416858684, Int.negSucc 28856861772718,
  Int.ofNat 1534912053235]

def row19 : List ℤ := [Int.ofNat 7064996983594415, Int.negSucc 6492640756739556, Int.ofNat 5030262446718829,
  Int.negSucc 3267808251377541, Int.ofNat 1762650252668904, Int.negSucc 777318176083810,
  Int.ofNat 273697872091432, Int.negSucc 74161056966259, Int.ofNat 14548366607778,
  Int.negSucc 1842494577369, Int.ofNat 113305860960]

def row20 : List ℤ := [Int.negSucc 5404031114792, Int.ofNat 4848245556506, Int.negSucc 3489356082751,
  Int.ofNat 1993536148060, Int.negSucc 886368535595, Int.ofNat 296514713288,
  Int.negSucc 70389818905, Int.ofNat 10595550913, Int.negSucc 761974126]

def row21 : List ℤ := [Int.negSucc 23755352221, Int.ofNat 20570298766, Int.negSucc 13255654564,
  Int.ofNat 6199580570, Int.negSucc 1997580721, Int.ofNat 398161382,
  Int.negSucc 37129331]

def row22 : List ℤ := [Int.negSucc 4232957, Int.ofNat 3421696, Int.negSucc 1764951,
  Int.ofNat 531125, Int.negSucc 71390]

def row23 : List ℤ := [Int.ofNat 78, Int.negSucc 51, Int.ofNat 13]

def row24 : List ℤ := [Int.ofNat 0]

def data : List (List ℤ) := [adjust 55 0 row0,
  adjust 55 1 row1,
  adjust 55 2 row2,
  adjust 55 3 row3,
  adjust 55 4 row4,
  adjust 55 5 row5,
  adjust 55 6 row6,
  adjust 55 7 row7,
  adjust 55 8 row8,
  adjust 55 9 row9,
  adjust 55 10 row10,
  adjust 55 11 row11,
  adjust 55 12 row12,
  adjust 55 13 row13,
  adjust 55 14 row14,
  adjust 55 15 row15,
  adjust 55 16 row16,
  adjust 55 17 row17,
  adjust 55 18 row18,
  adjust 55 19 row19,
  adjust 55 20 row20,
  adjust 55 21 row21,
  adjust 55 22 row22,
  adjust 55 23 row23,
  adjust 55 24 row24]

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def scale : ℕ := 1000000000000000000000

theorem cost0 : Charge 48 0 Rounded.row0 (adjust 55 0 row0) 9022891 scale := by
  unfold Charge
  decide +kernel

theorem cost1 : Charge 48 1 Rounded.row1 (adjust 55 1 row1) 26570839 scale := by
  unfold Charge
  decide +kernel

theorem cost2 : Charge 48 2 Rounded.row2 (adjust 55 2 row2) 48717587 scale := by
  unfold Charge
  decide +kernel

theorem cost3 : Charge 48 3 Rounded.row3 (adjust 55 3 row3) 38999183 scale := by
  unfold Charge
  decide +kernel

theorem cost4 : Charge 48 4 Rounded.row4 (adjust 55 4 row4) 60913199 scale := by
  unfold Charge
  decide +kernel

theorem cost5 : Charge 48 5 Rounded.row5 (adjust 55 5 row5) 155799849 scale := by
  unfold Charge
  decide +kernel

theorem cost6 : Charge 48 6 Rounded.row6 (adjust 55 6 row6) 298168914 scale := by
  unfold Charge
  decide +kernel

theorem cost7 : Charge 48 7 Rounded.row7 (adjust 55 7 row7) 112843615 scale := by
  unfold Charge
  decide +kernel

theorem cost8 : Charge 48 8 Rounded.row8 (adjust 55 8 row8) 101834180 scale := by
  unfold Charge
  decide +kernel

theorem cost9 : Charge 48 9 Rounded.row9 (adjust 55 9 row9) 69567524 scale := by
  unfold Charge
  decide +kernel

theorem cost10 : Charge 48 10 Rounded.row10 (adjust 55 10 row10) 147832369 scale := by
  unfold Charge
  decide +kernel

theorem cost11 : Charge 48 11 Rounded.row11 (adjust 55 11 row11) 158838544 scale := by
  unfold Charge
  decide +kernel

theorem cost12 : Charge 48 12 Rounded.row12 (adjust 55 12 row12) 141423258 scale := by
  unfold Charge
  decide +kernel

theorem cost13 : Charge 48 13 Rounded.row13 (adjust 55 13 row13) 304795154 scale := by
  unfold Charge
  decide +kernel

theorem cost14 : Charge 48 14 Rounded.row14 (adjust 55 14 row14) 613997617 scale := by
  unfold Charge
  decide +kernel

theorem cost15 : Charge 48 15 Rounded.row15 (adjust 55 15 row15) 777235795 scale := by
  unfold Charge
  decide +kernel

theorem cost16 : Charge 48 16 Rounded.row16 (adjust 55 16 row16) 926918606 scale := by
  unfold Charge
  decide +kernel

theorem cost17 : Charge 48 17 Rounded.row17 (adjust 55 17 row17) 1912624797 scale := by
  unfold Charge
  decide +kernel

theorem cost18 : Charge 48 18 Rounded.row18 (adjust 55 18 row18) 959423705 scale := by
  unfold Charge
  decide +kernel

theorem cost19 : Charge 48 19 Rounded.row19 (adjust 55 19 row19) 689563504 scale := by
  unfold Charge
  decide +kernel

theorem cost20 : Charge 48 20 Rounded.row20 (adjust 55 20 row20) 96889631 scale := by
  unfold Charge
  decide +kernel

theorem cost21 : Charge 48 21 Rounded.row21 (adjust 55 21 row21) 48473709 scale := by
  unfold Charge
  decide +kernel

theorem cost22 : Charge 48 22 Rounded.row22 (adjust 55 22 row22) 27650833 scale := by
  unfold Charge
  decide +kernel

theorem cost23 : Charge 48 23 Rounded.row23 (adjust 55 23 row23) 12673566 scale := by
  unfold Charge
  decide +kernel

theorem cost24 : Charge 48 24 Rounded.row24 (adjust 55 24 row24) 5108529 scale := by
  unfold Charge
  decide +kernel

theorem last : Subtotal 48 25 (Rounded.input.drop 25) [] 2949690 scale :=
  tailRows _ (by decide +kernel)

theorem tested : validLevel 48 Rounded.input data 31 4000000000000 := by
  have h := (includeRow cost0 (includeRow cost1 (includeRow cost2 (includeRow cost3
    (includeRow cost4 (includeRow cost5 (includeRow cost6 (includeRow cost7
    (includeRow cost8 (includeRow cost9 (includeRow cost10 (includeRow cost11
    (includeRow cost12 (includeRow cost13 (includeRow cost14 (includeRow cost15
    (includeRow cost16 (includeRow cost17 (includeRow cost18 (includeRow cost19
    (includeRow cost20 (includeRow cost21 (includeRow cost22 (includeRow cost23
    (includeRow cost24 last)))))))))))))))))))))))))
  exact finishRows h (by decide) (by decide +kernel)

theorem estimate : NearTable Rounded.input 48 (31/4000000000000) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one] using near tested (by decide)

end Submission.Obl.Clifford__trialGrowth.Repair.High.Level48
