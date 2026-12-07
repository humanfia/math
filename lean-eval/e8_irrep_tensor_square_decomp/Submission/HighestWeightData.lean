import Submission.E8RootSystem

namespace Submission.HighestWeightData

open Submission.E8RootSystem

def height (a : Index) : ℤ :=
  ∑ i, simpleCoeff a i

def positiveRoots : Finset Index :=
  Finset.univ.filter fun a => ∀ i, 0 ≤ simpleCoeff a i

def targetNumerator (a : Index) : ℤ :=
  height a + (simpleCoeff a 0 + simpleCoeff a 7)

/-- The Weyl dimension product for the E8 highest weight with Dynkin labels
`(1, 0, 0, 0, 0, 0, 0, 1)`. -/
def targetDimension : ℚ :=
  ∏ a ∈ positiveRoots, (targetNumerator a : ℚ) / (height a : ℚ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem positiveRoots_card : positiveRoots.card = 120 := by
  decide

def expectedHistogram : List (ℤ × ℤ × ℕ) :=
  [(1, 0, 6), (1, 1, 2), (2, 0, 5), (2, 1, 2), (3, 0, 5), (3, 1, 2),
    (4, 0, 4), (4, 1, 3), (5, 0, 4), (5, 1, 3), (6, 0, 2), (6, 1, 5),
    (7, 0, 2), (7, 1, 4), (7, 2, 1), (8, 0, 1), (8, 1, 4), (8, 2, 1),
    (9, 0, 1), (9, 1, 4), (9, 2, 1), (10, 1, 4), (10, 2, 2),
    (11, 1, 4), (11, 2, 2), (12, 1, 2), (12, 2, 3), (13, 1, 2),
    (13, 2, 3), (14, 1, 1), (14, 2, 3), (15, 1, 1), (15, 2, 3),
    (16, 1, 1), (16, 2, 3), (17, 2, 4), (18, 2, 2), (18, 3, 1),
    (19, 2, 2), (19, 3, 1), (20, 2, 1), (20, 3, 1), (21, 2, 1),
    (21, 3, 1), (22, 2, 1), (22, 3, 1), (23, 3, 2), (24, 3, 1),
    (25, 3, 1), (26, 3, 1), (27, 3, 1), (28, 3, 1), (29, 4, 1)]

def factorData (a : Index) : ℤ × ℤ :=
  (height a, simpleCoeff a 0 + simpleCoeff a 7)

def expectedFactors : Multiset (ℤ × ℤ) :=
  expectedHistogram.flatMap fun x => List.replicate x.2.2 (x.1, x.2.1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem factor_data_eq : positiveRoots.1.map factorData = expectedFactors := by
  decide

def factorValue (x : ℤ × ℤ) : ℚ :=
  ((x.1 + x.2 : ℤ) : ℚ) / (x.1 : ℚ)

def histogramDimension : ℚ :=
  (expectedFactors.map factorValue).prod

theorem targetDimension_eq_histogram : targetDimension = histogramDimension := by
  change (positiveRoots.1.map (fun a => factorValue (factorData a))).prod =
    (expectedFactors.map factorValue).prod
  exact congrArg (fun m : Multiset (ℤ × ℤ) => (m.map factorValue).prod) factor_data_eq

theorem histogramDimension_eq : histogramDimension = 779247 := by
  norm_num [histogramDimension, expectedFactors, expectedHistogram, factorValue]

theorem targetDimension_eq : targetDimension = 779247 := by
  rw [targetDimension_eq_histogram, histogramDimension_eq]

end Submission.HighestWeightData
