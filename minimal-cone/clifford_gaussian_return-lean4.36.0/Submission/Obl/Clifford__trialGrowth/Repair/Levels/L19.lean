import Submission.Obl.Clifford__trialGrowth.Repair.Charges
import Submission.Obl.Clifford__trialGrowth.Rounded
import Submission.Obl.Clifford__trialGrowth.Repair.Levels.L10

/-! ## Degree 19 projection of the fixed table

The rows are rounded after exact orthogonal projection onto Laurent
coefficients of polynomials divisible by the required radial power.
Projection quality is checked directly against the input table.
-/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High.Level19

def row0 : List ℤ := [Int.ofNat 3535452511, Int.negSucc 841995065, Int.ofNat 213874203,
  Int.negSucc 49408080, Int.ofNat 11884942, Int.negSucc 2290138,
  Int.negSucc 164453, Int.ofNat 432131, Int.negSucc 305619,
  Int.ofNat 185205, Int.negSucc 94525, Int.ofNat 40679,
  Int.negSucc 15750, Int.ofNat 4589, Int.ofNat 37,
  Int.negSucc 1209, Int.ofNat 1213, Int.negSucc 978,
  Int.ofNat 660, Int.negSucc 385]

def row1 : List ℤ := [Int.negSucc 2302351151, Int.ofNat 1973160105, Int.negSucc 1391921312,
  Int.ofNat 854593882, Int.negSucc 474907409, Int.ofNat 246477330,
  Int.negSucc 121485938, Int.ofNat 57018091, Int.negSucc 25445848,
  Int.ofNat 10770840, Int.negSucc 4282625, Int.ofNat 1570170,
  Int.negSucc 516637, Int.ofNat 144247, Int.negSucc 29304,
  Int.ofNat 2045, Int.ofNat 1055, Int.negSucc 348]

def row2 : List ℤ := [Int.ofNat 6194428033, Int.negSucc 5990288869, Int.ofNat 5368284035,
  Int.negSucc 4408046884, Int.ofNat 3306853006, Int.negSucc 2276380645,
  Int.ofNat 1447267608, Int.negSucc 853355654, Int.ofNat 466475453,
  Int.negSucc 235116329, Int.ofNat 108046400, Int.negSucc 44394780,
  Int.ofNat 15782418, Int.negSucc 4587724, Int.ofNat 978532,
  Int.negSucc 116238]

def row3 : List ℤ := [Int.negSucc 4385864089, Int.ofNat 4245402388, Int.negSucc 3867451197,
  Int.ofNat 3326895644, Int.negSucc 2677122213, Int.ofNat 1976019968,
  Int.negSucc 1311228898, Int.ofNat 769660058, Int.negSucc 393691128,
  Int.ofNat 172021029, Int.negSucc 62130837, Int.ofNat 17508567,
  Int.negSucc 3443235, Int.ofNat 356867]

def row4 : List ℤ := [Int.negSucc 89938953, Int.ofNat 118347245, Int.negSucc 194663683,
  Int.ofNat 280328207, Int.negSucc 315729601, Int.ofNat 272049850,
  Int.negSucc 178758377, Int.ofNat 89001300, Int.negSucc 32939869,
  Int.ofNat 8681219, Int.negSucc 1482061, Int.ofNat 126282]

def row5 : List ℤ := [Int.ofNat 3301788068, Int.negSucc 3047561369, Int.ofNat 2382421505,
  Int.negSucc 1551263699, Int.ofNat 819376686, Int.negSucc 338138107,
  Int.ofNat 103039281, Int.negSucc 21033541, Int.ofNat 2329078,
  Int.negSucc 63434]

def row6 : List ℤ := [Int.ofNat 560208484, Int.negSucc 519496072, Int.ofNat 408929537,
  Int.negSucc 263898683, Int.ofNat 132710486, Int.negSucc 48450974,
  Int.ofNat 11403248, Int.negSucc 1301609]

def row7 : List ℤ := [Int.negSucc 96675103, Int.ofNat 82410105, Int.negSucc 50411339,
  Int.ofNat 21185975, Int.negSucc 5527822, Int.ofNat 680783]

def row8 : List ℤ := [Int.negSucc 37017, Int.ofNat 30254, Int.negSucc 15189,
  Int.ofNat 3467]

def row9 : List ℤ := [Int.ofNat 431, Int.negSucc 216]

def data : List (List ℤ) := [adjust 31 0 row0,
  adjust 31 1 row1,
  adjust 31 2 row2,
  adjust 31 3 row3,
  adjust 31 4 row4,
  adjust 31 5 row5,
  adjust 31 6 row6,
  adjust 31 7 row7,
  adjust 31 8 row8,
  adjust 31 9 row9]

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def scale : ℕ := 100000000000000

theorem cost0 : Charge 19 0 Rounded.row0 (adjust 31 0 row0) 45733853 scale := by
  unfold Charge
  decide +kernel

theorem cost1 : Charge 19 1 Rounded.row1 (adjust 31 1 row1) 30643581 scale := by
  unfold Charge
  decide +kernel

theorem cost2 : Charge 19 2 Rounded.row2 (adjust 31 2 row2) 368077493 scale := by
  unfold Charge
  decide +kernel

theorem cost3 : Charge 19 3 Rounded.row3 (adjust 31 3 row3) 319889544 scale := by
  unfold Charge
  decide +kernel

theorem cost4 : Charge 19 4 Rounded.row4 (adjust 31 4 row4) 49906740 scale := by
  unfold Charge
  decide +kernel

theorem cost5 : Charge 19 5 Rounded.row5 (adjust 31 5 row5) 67224007 scale := by
  unfold Charge
  decide +kernel

theorem cost6 : Charge 19 6 Rounded.row6 (adjust 31 6 row6) 129698773 scale := by
  unfold Charge
  decide +kernel

theorem cost7 : Charge 19 7 Rounded.row7 (adjust 31 7 row7) 53181571 scale := by
  unfold Charge
  decide +kernel

theorem cost8 : Charge 19 8 Rounded.row8 (adjust 31 8 row8) 23484567 scale := by
  unfold Charge
  decide +kernel

theorem cost9 : Charge 19 9 Rounded.row9 (adjust 31 9 row9) 6883501 scale := by
  unfold Charge
  decide +kernel

theorem last : Subtotal 19 10 (Rounded.input.drop 10) [] 6671413 scale :=
  tailRows _ (by decide +kernel)

theorem tested : validLevel 19 Rounded.input data 111 10000000 := by
  have h := (includeRow cost0 (includeRow cost1 (includeRow cost2 (includeRow cost3
    (includeRow cost4 (includeRow cost5 (includeRow cost6 (includeRow cost7
    (includeRow cost8 (includeRow cost9 last))))))))))
  exact finishRows h (by decide) (by decide +kernel)

theorem estimate : NearTable Rounded.input 19 (111/10000000) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one] using near tested (by decide)

end Submission.Obl.Clifford__trialGrowth.Repair.High.Level19
