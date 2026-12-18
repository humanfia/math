import Submission.Obl.Clifford__trialGrowth.Repair.Charges
import Submission.Obl.Clifford__trialGrowth.Rounded
import Submission.Obl.Clifford__trialGrowth.Repair.Levels.L13

/-! ## Degree 28 projection of the fixed table

The rows are rounded after exact orthogonal projection onto Laurent
coefficients of polynomials divisible by the required radial power.
Projection quality is checked directly against the input table.
-/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High.Level28

def row0 : List ℤ := [Int.ofNat 905075842776, Int.negSucc 215550736794, Int.ofNat 54751795991,
  Int.negSucc 12648468805, Int.ofNat 3042545089, Int.negSucc 586275535,
  Int.negSucc 42100281, Int.ofNat 110625512, Int.negSucc 78238830,
  Int.ofNat 47412370, Int.negSucc 24198561, Int.ofNat 10413748,
  Int.negSucc 4032189, Int.ofNat 1174838, Int.ofNat 9389,
  Int.negSucc 309847, Int.ofNat 310405, Int.negSucc 250717,
  Int.ofNat 168903, Int.negSucc 98774, Int.ofNat 57745,
  Int.negSucc 33474, Int.ofNat 17054, Int.negSucc 8163,
  Int.ofNat 4309, Int.negSucc 2130, Int.ofNat 815,
  Int.negSucc 333, Int.ofNat 188]

def row1 : List ℤ := [Int.negSucc 589357672646, Int.ofNat 505085098484, Int.negSucc 356288959433,
  Int.ofNat 218734757129, Int.negSucc 121537221525, Int.ofNat 63061837502,
  Int.negSucc 31067192505, Int.ofNat 14566913996, Int.negSucc 6488144534,
  Int.ofNat 2735186821, Int.negSucc 1078050546, Int.ofNat 387391743,
  Int.negSucc 121186438, Int.ofNat 29016857, Int.negSucc 2327252,
  Int.negSucc 2413105, Int.ofNat 1508575, Int.negSucc 179693,
  Int.negSucc 540159, Int.ofNat 733533, Int.negSucc 628070,
  Int.ofNat 428102, Int.negSucc 251515, Int.ofNat 128302,
  Int.negSucc 53433, Int.ofNat 16266, Int.negSucc 2862]

def row2 : List ℤ := [Int.ofNat 1749159508250, Int.negSucc 1694317472604, Int.ofNat 1527548288207,
  Int.negSucc 1269847743163, Int.ofNat 972656938512, Int.negSucc 691327240859,
  Int.ofNat 460558613301, Int.negSucc 290232110433, Int.ofNat 174192337457,
  Int.negSucc 100051750620, Int.ofNat 55181401328, Int.negSucc 29281134375,
  Int.ofNat 14958486998, Int.negSucc 7354393780, Int.ofNat 3475356804,
  Int.negSucc 1574160350, Int.ofNat 680513723, Int.negSucc 279221782,
  Int.ofNat 107884158, Int.negSucc 38765396, Int.ofNat 12727783,
  Int.negSucc 3731223, Int.ofNat 937197, Int.negSucc 181819,
  Int.ofNat 20263]

def row3 : List ℤ := [Int.negSucc 7979464423708, Int.ofNat 7795667050118, Int.negSucc 7273193344443,
  Int.ofNat 6481323481808, Int.negSucc 5507051702336, Int.ofNat 4448955446213,
  Int.negSucc 3410057772214, Int.ofNat 2478501842425, Int.negSucc 1709062655391,
  Int.ofNat 1118726439638, Int.negSucc 695149480363, Int.ofNat 409626269302,
  Int.negSucc 228383076955, Int.ofNat 120005252868, Int.negSucc 59073871963,
  Int.ofNat 27010507371, Int.negSucc 11334480803, Int.ofNat 4291630512,
  Int.negSucc 1430567037, Int.ofNat 404574382, Int.negSucc 91431088,
  Int.ofNat 14764381, Int.negSucc 1286796]

def row4 : List ℤ := [Int.ofNat 10699572200091, Int.negSucc 10478816440307, Int.ofNat 9839652732421,
  Int.negSucc 8852255943213, Int.ofNat 7624979957015, Int.negSucc 6279682580857,
  Int.ofNat 4929273288078, Int.negSucc 3669406166420, Int.ofNat 2575131000113,
  Int.negSucc 1693630170120, Int.ofNat 1037863093650, Int.negSucc 588942751911,
  Int.ofNat 307190449801, Int.negSucc 145899381059, Int.ofNat 62311612125,
  Int.negSucc 23518077921, Int.ofNat 7649001595, Int.negSucc 2063262849,
  Int.ofNat 433723571, Int.negSucc 63314454, Int.ofNat 4829419]

def row5 : List ℤ := [Int.ofNat 4652545596603, Int.negSucc 4546530115965, Int.ofNat 4240210870715,
  Int.negSucc 3768439550536, Int.ofNat 3183733938184, Int.negSucc 2544702205842,
  Int.ofNat 1907943959076, Int.negSucc 1326234345446, Int.ofNat 843781984746,
  Int.negSucc 485439446501, Int.ofNat 249662317706, Int.negSucc 113322876115,
  Int.ofNat 44617195810, Int.negSucc 14852380363, Int.ofNat 4022162078,
  Int.negSucc 834689782, Int.ofNat 119946985, Int.negSucc 9686073,
  Int.ofNat 217620]

def row6 : List ℤ := [Int.negSucc 5579791296043, Int.ofNat 5340451486239, Int.negSucc 4676977805675,
  Int.ofNat 3734991877606, Int.negSucc 2704993054694, Int.ofNat 1765176344869,
  Int.negSucc 1032374918649, Int.ofNat 540192202639, Int.negSucc 253611031709,
  Int.ofNat 107261396381, Int.negSucc 40632169766, Int.ofNat 13358604530,
  Int.negSucc 3544256493, Int.ofNat 655241235, Int.negSucc 52584701,
  Int.negSucc 7390908, Int.ofNat 1786243]

def row7 : List ℤ := [Int.ofNat 9538879293399, Int.negSucc 9210532138187, Int.ofNat 8286632397943,
  Int.negSucc 6931918861110, Int.ofNat 5367919297690, Int.negSucc 3818753023808,
  Int.ofNat 2466769015106, Int.negSucc 1423835746371, Int.ofNat 719533900896,
  Int.negSucc 310435025514, Int.ofNat 110776029353, Int.negSucc 31321523867,
  Int.ofNat 6574831816, Int.negSucc 911484417, Int.ofNat 62703893]

def row8 : List ℤ := [Int.negSucc 19778461627756, Int.ofNat 18739575164465, Int.negSucc 15916077722697,
  Int.ofNat 12065135308903, Int.negSucc 8102973270601, Int.ofNat 4770129116381,
  Int.negSucc 2425724592960, Int.ofNat 1044698147233, Int.negSucc 370766313122,
  Int.ofNat 104200704366, Int.negSucc 21768475482, Int.ofNat 3009706812,
  Int.negSucc 206955901]

def row9 : List ℤ := [Int.ofNat 5399308374013, Int.negSucc 4992713185612, Int.ofNat 3940788376399,
  Int.negSucc 2640844339456, Int.ofNat 1488011319564, Int.negSucc 694238075112,
  Int.ofNat 261958903387, Int.negSucc 77064329602, Int.ofNat 16633046355,
  Int.negSucc 2349285664, Int.ofNat 163383348]

def row10 : List ℤ := [Int.ofNat 503446814705, Int.negSucc 455286556422, Int.ofNat 335643615847,
  Int.negSucc 199651899286, Int.ofNat 93981793741, Int.negSucc 33865028609,
  Int.ofNat 8815643612, Int.negSucc 1482373727, Int.ofNat 121397829]

def row11 : List ℤ := [Int.ofNat 14025710491, Int.negSucc 12224827908, Int.ofNat 8034320634,
  Int.negSucc 3883738940, Int.ofNat 1311187408, Int.negSucc 277721226,
  Int.ofNat 27925008]

def row12 : List ℤ := [Int.ofNat 49488032, Int.negSucc 40253902, Int.ofNat 21156957,
  Int.negSucc 6570263, Int.ofNat 923251]

def row13 : List ℤ := [Int.ofNat 9331, Int.negSucc 6333, Int.ofNat 1671]

def row14 : List ℤ := [Int.ofNat 0]

def data : List (List ℤ) := [adjust 39 0 row0,
  adjust 39 1 row1,
  adjust 39 2 row2,
  adjust 39 3 row3,
  adjust 39 4 row4,
  adjust 39 5 row5,
  adjust 39 6 row6,
  adjust 39 7 row7,
  adjust 39 8 row8,
  adjust 39 9 row9,
  adjust 39 10 row10,
  adjust 39 11 row11,
  adjust 39 12 row12,
  adjust 39 13 row13,
  adjust 39 14 row14]

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def scale : ℕ := 10000000000000000

theorem cost0 : Charge 28 0 Rounded.row0 (adjust 39 0 row0) 3614964 scale := by
  unfold Charge
  decide +kernel

theorem cost1 : Charge 28 1 Rounded.row1 (adjust 39 1 row1) 62265290 scale := by
  unfold Charge
  decide +kernel

theorem cost2 : Charge 28 2 Rounded.row2 (adjust 39 2 row2) 4429885 scale := by
  unfold Charge
  decide +kernel

theorem cost3 : Charge 28 3 Rounded.row3 (adjust 39 3 row3) 206799782 scale := by
  unfold Charge
  decide +kernel

theorem cost4 : Charge 28 4 Rounded.row4 (adjust 39 4 row4) 181697491 scale := by
  unfold Charge
  decide +kernel

theorem cost5 : Charge 28 5 Rounded.row5 (adjust 39 5 row5) 20769336 scale := by
  unfold Charge
  decide +kernel

theorem cost6 : Charge 28 6 Rounded.row6 (adjust 39 6 row6) 39985202 scale := by
  unfold Charge
  decide +kernel

theorem cost7 : Charge 28 7 Rounded.row7 (adjust 39 7 row7) 14099031 scale := by
  unfold Charge
  decide +kernel

theorem cost8 : Charge 28 8 Rounded.row8 (adjust 39 8 row8) 42474824 scale := by
  unfold Charge
  decide +kernel

theorem cost9 : Charge 28 9 Rounded.row9 (adjust 39 9 row9) 73092747 scale := by
  unfold Charge
  decide +kernel

theorem cost10 : Charge 28 10 Rounded.row10 (adjust 39 10 row10) 132355360 scale := by
  unfold Charge
  decide +kernel

theorem cost11 : Charge 28 11 Rounded.row11 (adjust 39 11 row11) 133029059 scale := by
  unfold Charge
  decide +kernel

theorem cost12 : Charge 28 12 Rounded.row12 (adjust 39 12 row12) 62039270 scale := by
  unfold Charge
  decide +kernel

theorem cost13 : Charge 28 13 Rounded.row13 (adjust 39 13 row13) 21008900 scale := by
  unfold Charge
  decide +kernel

theorem cost14 : Charge 28 14 Rounded.row14 (adjust 39 14 row14) 6872919 scale := by
  unfold Charge
  decide +kernel

theorem last : Subtotal 28 15 (Rounded.input.drop 15) [] 3148191 scale :=
  tailRows _ (by decide +kernel)

theorem tested : validLevel 28 Rounded.input data 101 1000000000 := by
  have h := (includeRow cost0 (includeRow cost1 (includeRow cost2 (includeRow cost3
    (includeRow cost4 (includeRow cost5 (includeRow cost6 (includeRow cost7
    (includeRow cost8 (includeRow cost9 (includeRow cost10 (includeRow cost11
    (includeRow cost12 (includeRow cost13 (includeRow cost14 last)))))))))))))))
  exact finishRows h (by decide) (by decide +kernel)

theorem estimate : NearTable Rounded.input 28 (101/1000000000) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one] using near tested (by decide)

end Submission.Obl.Clifford__trialGrowth.Repair.High.Level28
