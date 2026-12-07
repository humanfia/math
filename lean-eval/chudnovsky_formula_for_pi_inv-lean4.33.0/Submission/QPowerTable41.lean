import Submission.QDefinitions41

namespace Submission.Helpers

lemma getD_padDigits {n i : Nat} (xs : List Nat) (hi : i < n) :
    (padDigits n xs).getD i 0 = xs.getD i 0 := by
  rw [padDigits]
  by_cases h : i < (xs.take n).length
  · rw [List.getD_append _ _ _ _ h]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt hi]
  · have htake : (xs.take n).length ≤ i := Nat.le_of_not_gt h
    rw [List.getD_append_right _ _ _ _ htake]
    have hrep : i - (xs.take n).length <
        n - (xs.take n).length := by omega
    have hzero :
        (List.replicate (n - (xs.take n).length) 0).getD
            (i - (xs.take n).length) 0 = 0 :=
      List.getD_replicate (x := (0 : Nat)) (y := 0) hrep
    rw [hzero]
    have hxi : xs.length ≤ i := by
      simp only [List.length_take] at htake
      omega
    exact (List.getD_eq_default xs 0 hxi).symm

lemma tsGet_tsOfNatDigits {n i : Nat} (xs : List Nat) (hi : i < n) :
    tsGet (tsOfNatDigits n xs) i = (xs.getD i 0 : Int) := by
  simp [tsGet, tsOfNatDigits, hi]

lemma foldl_add_range_int (f : Nat → Int) (n : Nat) :
    (Array.range n).foldl (fun s k ↦ s + f k) 0 =
      ∑ k ∈ Finset.range n, f k := by
  rw [← Array.foldl_toList, Array.toList_range, ← List.foldl_map,
    ← List.sum_eq_foldl]
  rfl

lemma tsMul_tsOfNatDigits (n : Nat) (xs ys : List Nat) :
    tsMul n (tsOfNatDigits n xs) (tsOfNatDigits n ys) =
      tsOfNatDigits n (digitMul xs ys) := by
  apply Array.ext
  · simp [tsMul, tsOfNatDigits]
  · intro i hi₁ hi₂
    have hi : i < n := by simpa [tsMul] using hi₁
    have hget :
        tsGet (tsMul n (tsOfNatDigits n xs) (tsOfNatDigits n ys)) i =
          tsGet (tsOfNatDigits n (digitMul xs ys)) i := by
      rw [tsGet_mul _ _ hi, foldl_add_range_int,
        tsGet_tsOfNatDigits _ hi, getD_digitMul]
      push_cast
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_range] at hk
      rw [tsGet_tsOfNatDigits _ (by omega),
        tsGet_tsOfNatDigits _ (by omega)]
    simpa [tsGet, hi₁, hi₂] using hget

lemma tsMul_tsOfNatDigits_of_pad (n : Nat) (xs ys zs : List Nat)
    (hpad : padDigits n (digitMul xs ys) = zs) :
    tsMul n (tsOfNatDigits n xs) (tsOfNatDigits n ys) =
      tsOfNatDigits n zs := by
  rw [tsMul_tsOfNatDigits]
  apply Array.ext
  · simp [tsOfNatDigits]
  · intro i hi₁ hi₂
    have hi : i < n := by simpa [tsOfNatDigits] using hi₁
    have hget := congrArg (fun ds : List Nat ↦ ds.getD i 0) hpad
    rw [getD_padDigits _ hi] at hget
    simpa [tsOfNatDigits, hi₁, hi₂] using congrArg Int.ofNat hget

set_option maxHeartbeats 0 in
lemma powerDigitsAt_succ_mul (i : Fin 41) :
    padDigits 1765
        (digitMul (powerDigitsAt (i.1 + 1)) powerDigits1) =
      powerDigitsAt (i.1 + 2) := by
  rcases i with ⟨i, hi⟩
  interval_cases i <;>
    first
    | exact powerDigits2_mul
    | exact powerDigits3_mul
    | exact powerDigits4_mul
    | exact powerDigits5_mul
    | exact powerDigits6_mul
    | exact powerDigits7_mul
    | exact powerDigits8_mul
    | exact powerDigits9_mul
    | exact powerDigits10_mul
    | exact powerDigits11_mul
    | exact powerDigits12_mul
    | exact powerDigits13_mul
    | exact powerDigits14_mul
    | exact powerDigits15_mul
    | exact powerDigits16_mul
    | exact powerDigits17_mul
    | exact powerDigits18_mul
    | exact powerDigits19_mul
    | exact powerDigits20_mul
    | exact powerDigits21_mul
    | exact powerDigits22_mul
    | exact powerDigits23_mul
    | exact powerDigits24_mul
    | exact powerDigits25_mul
    | exact powerDigits26_mul
    | exact powerDigits27_mul
    | exact powerDigits28_mul
    | exact powerDigits29_mul
    | exact powerDigits30_mul
    | exact powerDigits31_mul
    | exact powerDigits32_mul
    | exact powerDigits33_mul
    | exact powerDigits34_mul
    | exact powerDigits35_mul
    | exact powerDigits36_mul
    | exact powerDigits37_mul
    | exact powerDigits38_mul
    | exact powerDigits39_mul
    | exact powerDigits40_mul
    | exact powerDigits41_mul
    | exact powerDigits42_mul

end Submission.Helpers
