import Submission.Obl.Clifford__trialGrowth.Repair.Charges
import Submission.Obl.Clifford__trialGrowth.Rounded
import Submission.Obl.Clifford__trialGrowth.Repair.Levels.L19

/-! ## Degree 36 projection of the fixed table

The rows are rounded after exact orthogonal projection onto Laurent
coefficients of polynomials divisible by the required radial power.
Projection quality is checked directly against the input table.
-/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High.Level36

def row0 : List ℤ := [Int.ofNat 57924853937692, Int.negSucc 13795247154881, Int.ofNat 3504114943417,
  Int.negSucc 809502003593, Int.ofNat 194722885709, Int.negSucc 37521634333,
  Int.negSucc 2694418066, Int.ofNat 7080032766, Int.negSucc 5007285155,
  Int.ofNat 3034391665, Int.negSucc 1548707974, Int.ofNat 666479901,
  Int.negSucc 258060177, Int.ofNat 75189612, Int.ofNat 600868,
  Int.negSucc 19830251, Int.ofNat 19865902, Int.negSucc 16045948,
  Int.ofNat 10809773, Int.negSucc 6321586, Int.ofNat 3695687,
  Int.negSucc 2142412, Int.ofNat 1091462, Int.negSucc 522506,
  Int.ofNat 275800, Int.negSucc 136405, Int.ofNat 52155,
  Int.negSucc 21384, Int.ofNat 12057, Int.negSucc 4279,
  Int.ofNat 346, Int.negSucc 435, Int.ofNat 531,
  Int.negSucc 17, Int.negSucc 55, Int.negSucc 104,
  Int.ofNat 78]

def row1 : List ℤ := [Int.negSucc 37719110272643, Int.ofNat 32325664810153, Int.negSucc 22802709772336,
  Int.ofNat 13999237291737, Int.negSucc 7778590132196, Int.ofNat 4036159390480,
  Int.negSucc 1988494745052, Int.ofNat 932468451101, Int.negSucc 415417745856,
  Int.ofNat 175218128725, Int.negSucc 69150359070, Int.ofNat 24936572272,
  Int.negSucc 7887391986, Int.ofNat 1976244483, Int.negSucc 255729950,
  Int.negSucc 59949349, Int.ofNat 14104734, Int.ofNat 59312081,
  Int.negSucc 94319885, Int.ofNat 96345237, Int.negSucc 80086134,
  Int.ofNat 58729418, Int.negSucc 39906872, Int.ofNat 25597577,
  Int.negSucc 15507874, Int.ofNat 8947983, Int.negSucc 4976513,
  Int.ofNat 2650897, Int.negSucc 1332087, Int.ofNat 631763,
  Int.negSucc 281843, Int.ofNat 112506, Int.negSucc 36982,
  Int.ofNat 9344, Int.negSucc 1573]

def row2 : List ℤ := [Int.ofNat 111956065473157, Int.negSucc 108446113393224, Int.ofNat 97772702255221,
  Int.negSucc 81279568576647, Int.ofNat 62258952629506, Int.negSucc 44253354940507,
  Int.ofNat 29483588850729, Int.negSucc 18582059462989, Int.ofNat 11154840216421,
  Int.negSucc 6409147279945, Int.ofNat 3536746356863, Int.negSucc 1878444618496,
  Int.ofNat 961139592043, Int.negSucc 473863762713, Int.ofNat 225043111315,
  Int.negSucc 102862679318, Int.ofNat 45227709866, Int.negSucc 19166728892,
  Int.ofNat 7884604733, Int.negSucc 3202660867, Int.ofNat 1330872276,
  Int.negSucc 596385033, Int.ofNat 298683524, Int.negSucc 164331051,
  Int.ofNat 94196852, Int.negSucc 53231299, Int.ofNat 28360827,
  Int.negSucc 13819078, Int.ofNat 6024874, Int.negSucc 2272939,
  Int.ofNat 691466, Int.negSucc 148163, Int.ofNat 16508]

def row3 : List ℤ := [Int.negSucc 573148938779098, Int.ofNat 560625948777512, Int.negSucc 524958244752551,
  Int.ofNat 470726179400907, Int.negSucc 403725245517646, Int.ofNat 330551549068023,
  Int.negSucc 258117906618269, Int.ofNat 192388218127289, Int.negSucc 137167064328594,
  Int.ofNat 93794249120044, Int.negSucc 61670462239663, Int.ofNat 39079576641671,
  Int.negSucc 23911882888418, Int.ofNat 14146997769045, Int.negSucc 8099447278864,
  Int.ofNat 4488500779511, Int.negSucc 2406882046529, Int.ofNat 1247562993394,
  Int.negSucc 623919859135, Int.ofNat 300243342757, Int.negSucc 138494467716,
  Int.ofNat 60913829393, Int.negSucc 25366880034, Int.ofNat 9909736520,
  Int.negSucc 3586714851, Int.ofNat 1182346022, Int.negSucc 346729738,
  Int.ofNat 87518709, Int.negSucc 18050209, Int.ofNat 2745499,
  Int.negSucc 233687]

def row4 : List ℤ := [Int.ofNat 3020835543206542, Int.negSucc 2970706526852304, Int.ofNat 2824922055901842,
  Int.negSucc 2596923001906274, Int.ofNat 2307227158433972, Int.negSucc 1980094889492552,
  Int.ofNat 1640071472516738, Int.negSucc 1309496283491683, Int.ofNat 1006683885591808,
  Int.negSucc 744414901192196, Int.ofNat 529132217167979, Int.negSucc 361307405579711,
  Int.ofNat 236837118847680, Int.negSucc 148890327731761, Int.ofNat 89645349322699,
  Int.negSucc 51591961913829, Int.ofNat 28304644277827, Int.negSucc 14749957053849,
  Int.ofNat 7266604993128, Int.negSucc 3363683534655, Int.ofNat 1451382368146,
  Int.negSucc 577719238930, Int.ofNat 209236404811, Int.negSucc 67671304320,
  Int.ofNat 19034580027, Int.negSucc 4477704795, Int.ofNat 827423352,
  Int.negSucc 107027305, Int.ofNat 7294080]

def row5 : List ℤ := [Int.negSucc 4291632585795958, Int.ofNat 4224517122840022, Int.negSucc 4028983165818508,
  Int.ofNat 3721607342404945, Int.negSucc 3327581693842817, Int.ofNat 2877754961241957,
  Int.negSucc 2404856593518752, Int.ofNat 1939410304163853, Int.negSucc 1506565153221690,
  Int.ofNat 1124516788431836, Int.negSucc 804116332079582, Int.ofNat 549095741789046,
  Int.negSucc 356854088921450, Int.ofNat 219939816993334, Int.negSucc 128057008329937,
  Int.ofNat 70125320719596, Int.negSucc 35929984118416, Int.ofNat 17115331453911,
  Int.negSucc 7519446956388, Int.ofNat 3015745485472, Int.negSucc 1089268801396,
  Int.ofNat 347871433156, Int.negSucc 95701142607, Int.ofNat 21810230207,
  Int.negSucc 3865185007, Int.ofNat 473860938, Int.negSucc 30159858]

def row6 : List ℤ := [Int.negSucc 5135171900319092, Int.ofNat 5040475811328695, Int.negSucc 4765867379116958,
  Int.ofNat 4338405589595965, Int.negSucc 3798841075020991, Int.ofNat 3195777414308863,
  Int.negSucc 2578733988350424, Int.ofNat 1991573341050118, Int.negSucc 1467857329156922,
  Int.ofNat 1028700903496380, Int.negSucc 682646528937627, Int.ofNat 427021386714965,
  Int.negSucc 250603578788508, Int.ofNat 137266794336429, Int.negSucc 69760777342373,
  Int.ofNat 32660775973294, Int.negSucc 13961654523377, Int.ofNat 5386783082421,
  Int.negSucc 1847127736467, Int.ofNat 551052878520, Int.negSucc 138776662936,
  Int.ofNat 28222851331, Int.negSucc 4322715287, Int.ofNat 440057274,
  Int.negSucc 22104287]

def row7 : List ℤ := [Int.ofNat 4267222192286272, Int.negSucc 4163086275010983, Int.ofNat 3865493773086778,
  Int.negSucc 3415409303941338, Int.ofNat 2870730826002321, Int.negSucc 2294361715450812,
  Int.ofNat 1742875405672895, Int.negSucc 1258151898251351, Int.ofNat 863285723002310,
  Int.negSucc 563192244905590, Int.ofNat 349155836528706, Int.negSucc 205193172263020,
  Int.ofNat 113696621364781, Int.negSucc 58891735905654, Int.ofNat 28188204338052,
  Int.negSucc 12288357360193, Int.ofNat 4791732598310, Int.negSucc 1633082138815,
  Int.ofNat 471617051488, Int.negSucc 110467057737, Int.ofNat 19620436471,
  Int.negSucc 2343660503, Int.ofNat 141004094]

def row8 : List ℤ := [Int.ofNat 17584850227006394, Int.negSucc 17043233048802267, Int.ofNat 15512125690713116,
  Int.negSucc 13247312938021460, Int.ofNat 10599549214516515, Int.negSucc 7929298104018478,
  Int.ofNat 5530527601878413, Int.negSucc 3584199717545738, Int.ofNat 2149412803664848,
  Int.negSucc 1186828633620162, Int.ofNat 599644241867042, Int.negSucc 274963503941011,
  Int.ofNat 113142597909129, Int.negSucc 41116763417183, Int.ofNat 12898416117580,
  Int.negSucc 3378031745263, Int.ofNat 701344071152, Int.negSucc 105414787678,
  Int.ofNat 9281191637, Int.negSucc 101804126, Int.negSucc 47491961]

def row9 : List ℤ := [Int.negSucc 29378947413113051, Int.ofNat 28406960863823070, Int.negSucc 25672148662467271,
  Int.ofNat 21665049753864255, Int.negSucc 17047088962791930, Int.ofNat 12478084767601590,
  Int.negSucc 8469803180128872, Int.ofNat 5308123389539912, Int.negSucc 3053617296586719,
  Int.ofNat 1600064807691520, Int.negSucc 756033770208101, Int.ofNat 317985382088190,
  Int.negSucc 117090421911615, Int.ofNat 36939389219715, Int.negSucc 9697476952430,
  Int.ofNat 2032209116337, Int.negSucc 318557897216, Int.ofNat 33197990220,
  Int.negSucc 1725400048]

def row10 : List ℤ := [Int.ofNat 34599823807219983, Int.negSucc 33210320740384787, Int.ofNat 29352686386565967,
  Int.negSucc 23851530918877920, Int.ofNat 17770425620486665, Int.negSucc 12090733985200273,
  Int.ofNat 7471375350081226, Int.negSucc 4163080777310425, Int.ofNat 2072399410441694,
  Int.negSucc 910818268776801, Int.ofNat 348059013531534, Int.negSucc 113338722782879,
  Int.ofNat 30591239574462, Int.negSucc 6574389489659, Int.ofNat 1055519251473,
  Int.negSucc 112639776771, Int.ofNat 5999059890]

def row11 : List ℤ := [Int.negSucc 15310480930270697, Int.ofNat 14522206308790237, Int.negSucc 12383071750548185,
  Int.ofNat 9470213730336417, Int.negSucc 6469873686771699, Int.ofNat 3925734752999971,
  Int.negSucc 2098973777631674, Int.ofNat 978568330732972, Int.negSucc 392283560176680,
  Int.ofNat 132680633672709, Int.negSucc 36871363223068, Int.ofNat 8095060819755,
  Int.negSucc 1318485500916, Int.ofNat 141843296147, Int.negSucc 7571660764]

def row12 : List ℤ := [Int.ofNat 365130115541915, Int.negSucc 332599627660618, Int.ofNat 250099258643708,
  Int.negSucc 152466836002212, Int.ofNat 72177330988547, Int.negSucc 23549913873445,
  Int.ofNat 2636780235342, Int.ofNat 2479832993465, Int.negSucc 1958045890843,
  Int.ofNat 788115505620, Int.negSucc 200678272791, Int.ofNat 30969992112,
  Int.negSucc 2244430259]

def row13 : List ℤ := [Int.ofNat 396409927744028, Int.negSucc 365157479339095, Int.ofNat 284933057304427,
  Int.negSucc 187332159364600, Int.ofNat 102779449688625, Int.negSucc 46344718659960,
  Int.ofNat 16777617887944, Int.negSucc 4701407340990, Int.ofNat 959735401375,
  Int.negSucc 127318485800, Int.ofNat 8259036576]

def row14 : List ℤ := [Int.ofNat 10238380194487, Int.negSucc 9226809442362, Int.ofNat 6730974575736,
  Int.negSucc 3933235374008, Int.ofNat 1805035943667, Int.negSucc 628999712574,
  Int.ofNat 156991744061, Int.negSucc 25080396520, Int.ofNat 1932565327]

def row15 : List ℤ := [Int.ofNat 34721673779, Int.negSucc 30174973025, Int.ofNat 19656757489,
  Int.negSucc 9361037495, Int.ofNat 3093706700, Int.negSucc 637134684,
  Int.ofNat 61844251]

def row16 : List ℤ := [Int.ofNat 9576844, Int.negSucc 7773407, Int.ofNat 4059440,
  Int.negSucc 1246903, Int.ofNat 172456]

def row17 : List ℤ := [Int.negSucc 1281, Int.ofNat 864, Int.negSucc 222]

def row18 : List ℤ := [Int.ofNat 0]

def data : List (List ℤ) := [adjust 45 0 row0,
  adjust 45 1 row1,
  adjust 45 2 row2,
  adjust 45 3 row3,
  adjust 45 4 row4,
  adjust 45 5 row5,
  adjust 45 6 row6,
  adjust 45 7 row7,
  adjust 45 8 row8,
  adjust 45 9 row9,
  adjust 45 10 row10,
  adjust 45 11 row11,
  adjust 45 12 row12,
  adjust 45 13 row13,
  adjust 45 14 row14,
  adjust 45 15 row15,
  adjust 45 16 row16,
  adjust 45 17 row17,
  adjust 45 18 row18]

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def scale : ℕ := 1000000000000000000

theorem cost0 : Charge 36 0 Rounded.row0 (adjust 45 0 row0) 4673125 scale := by
  unfold Charge
  decide +kernel

theorem cost1 : Charge 36 1 Rounded.row1 (adjust 45 1 row1) 43085505 scale := by
  unfold Charge
  decide +kernel

theorem cost2 : Charge 36 2 Rounded.row2 (adjust 45 2 row2) 33398462 scale := by
  unfold Charge
  decide +kernel

theorem cost3 : Charge 36 3 Rounded.row3 (adjust 45 3 row3) 41638365 scale := by
  unfold Charge
  decide +kernel

theorem cost4 : Charge 36 4 Rounded.row4 (adjust 45 4 row4) 231184710 scale := by
  unfold Charge
  decide +kernel

theorem cost5 : Charge 36 5 Rounded.row5 (adjust 45 5 row5) 170272075 scale := by
  unfold Charge
  decide +kernel

theorem cost6 : Charge 36 6 Rounded.row6 (adjust 45 6 row6) 21137264 scale := by
  unfold Charge
  decide +kernel

theorem cost7 : Charge 36 7 Rounded.row7 (adjust 45 7 row7) 27963885 scale := by
  unfold Charge
  decide +kernel

theorem cost8 : Charge 36 8 Rounded.row8 (adjust 45 8 row8) 65996443 scale := by
  unfold Charge
  decide +kernel

theorem cost9 : Charge 36 9 Rounded.row9 (adjust 45 9 row9) 60615233 scale := by
  unfold Charge
  decide +kernel

theorem cost10 : Charge 36 10 Rounded.row10 (adjust 45 10 row10) 63924827 scale := by
  unfold Charge
  decide +kernel

theorem cost11 : Charge 36 11 Rounded.row11 (adjust 45 11 row11) 141895035 scale := by
  unfold Charge
  decide +kernel

theorem cost12 : Charge 36 12 Rounded.row12 (adjust 45 12 row12) 321552251 scale := by
  unfold Charge
  decide +kernel

theorem cost13 : Charge 36 13 Rounded.row13 (adjust 45 13 row13) 311248862 scale := by
  unfold Charge
  decide +kernel

theorem cost14 : Charge 36 14 Rounded.row14 (adjust 45 14 row14) 549887520 scale := by
  unfold Charge
  decide +kernel

theorem cost15 : Charge 36 15 Rounded.row15 (adjust 45 15 row15) 219552084 scale := by
  unfold Charge
  decide +kernel

theorem cost16 : Charge 36 16 Rounded.row16 (adjust 45 16 row16) 60698679 scale := by
  unfold Charge
  decide +kernel

theorem cost17 : Charge 36 17 Rounded.row17 (adjust 45 17 row17) 16171053 scale := by
  unfold Charge
  decide +kernel

theorem cost18 : Charge 36 18 Rounded.row18 (adjust 45 18 row18) 3852527 scale := by
  unfold Charge
  decide +kernel

theorem last : Subtotal 36 19 (Rounded.input.drop 19) [] 996194 scale :=
  tailRows _ (by decide +kernel)

theorem tested : validLevel 36 Rounded.input data 239 100000000000 := by
  have h := (includeRow cost0 (includeRow cost1 (includeRow cost2 (includeRow cost3
    (includeRow cost4 (includeRow cost5 (includeRow cost6 (includeRow cost7
    (includeRow cost8 (includeRow cost9 (includeRow cost10 (includeRow cost11
    (includeRow cost12 (includeRow cost13 (includeRow cost14 (includeRow cost15
    (includeRow cost16 (includeRow cost17 (includeRow cost18 last)))))))))))))))))))
  exact finishRows h (by decide) (by decide +kernel)

theorem estimate : NearTable Rounded.input 36 (239/100000000000) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one] using near tested (by decide)

end Submission.Obl.Clifford__trialGrowth.Repair.High.Level36
