import Submission.QPowerTable41

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

def powerCoefficientBound : Nat := 10 ^ 1467

def phi41RowTermBound : Nat :=
  phi41CoefficientBound * powerCoefficientBound

def phi41RowCoefficientBound : Nat :=
  43 * phi41RowTermBound

def phi41RowLengthBound : Nat :=
  43 * (42 + 1765)

def phi41PrincipalTermBound : Nat :=
  phi41RowLengthBound * phi41RowCoefficientBound * powerCoefficientBound

def phi41PrincipalCoefficientBound : Nat :=
  43 * phi41PrincipalTermBound

lemma ofDigits_digitScale (base c : Nat) (xs : List Nat) :
    Nat.ofDigits base (digitScale c xs) =
      c * Nat.ofDigits base xs := by
  induction xs with
  | nil => simp [digitScale]
  | cons x xs ih =>
      simp only [digitScale, List.map_cons, Nat.ofDigits_cons]
      change c * x + base * Nat.ofDigits base (digitScale c xs) =
        c * (x + base * Nat.ofDigits base xs)
      rw [ih]
      ring

lemma ofDigits_digitShift (base s : Nat) (xs : List Nat) :
    Nat.ofDigits base (digitShift s xs) =
      base ^ s * Nat.ofDigits base xs := by
  simp [digitShift, Nat.ofDigits_append]

lemma ofDigits_digitExpand (base p : Nat) (hp : 0 < p)
    (xs : List Nat) :
    Nat.ofDigits base (digitExpand p xs) =
      Nat.ofDigits (base ^ p) xs := by
  induction xs with
  | nil => simp [digitExpand]
  | cons x xs ih =>
      simp only [digitExpand, Nat.ofDigits_cons, Nat.ofDigits_append,
        Nat.ofDigits_replicate_zero, zero_add, List.length_replicate, ih]
      rw [← mul_assoc, show base * base ^ (p - 1) = base ^ p by
        rw [← pow_succ']
        congr 1
        omega]

lemma getD_digitScale (c : Nat) (xs : List Nat) (n : Nat) :
    (digitScale c xs).getD n 0 = c * xs.getD n 0 := by
  simpa [digitScale] using
    List.getD_map (l := xs) (d := 0) (f := fun x => c * x)

lemma getD_digitShift (s : Nat) (xs : List Nat) (n : Nat) :
    (digitShift s xs).getD n 0 =
      if s ≤ n then xs.getD (n - s) 0 else 0 := by
  by_cases h : s ≤ n
  · rw [if_pos h, digitShift,
      List.getD_append_right _ _ _ _ (by simpa using h)]
    simp
  · have hn : n < s := Nat.lt_of_not_ge h
    rw [if_neg h, digitShift,
      List.getD_append _ _ _ _ (by simpa using hn)]
    exact List.getD_replicate (x := (0 : Nat)) (y := 0) hn

lemma getD_digitExpand (p : Nat) (hp : 0 < p) (xs : List Nat) (n : Nat) :
    (digitExpand p xs).getD n 0 =
      if p ∣ n then xs.getD (n / p) 0 else 0 := by
  induction xs generalizing n with
  | nil => simp [digitExpand]
  | cons x xs ih =>
      cases n with
      | zero => simp [digitExpand]
      | succ n =>
          simp only [digitExpand, List.getD_cons_succ]
          by_cases hsmall : n < p - 1
          · rw [List.getD_append _ _ _ _ (by simpa using hsmall)]
            rw [List.getD_replicate (x := (0 : Nat)) (y := 0)
              (by simpa using hsmall)]
            have hlt : n + 1 < p := by omega
            have hndvd : ¬p ∣ n + 1 :=
              Nat.not_dvd_of_pos_of_lt (by omega) hlt
            simp [hndvd]
          · have hlarge : p - 1 ≤ n := Nat.le_of_not_gt hsmall
            rw [List.getD_append_right _ _ _ _ (by simpa using hlarge)]
            simp only [List.length_replicate]
            rw [ih]
            have heq : n + 1 = (n - (p - 1)) + p := by omega
            by_cases hdvd : p ∣ n + 1
            · obtain ⟨q, hq⟩ := hdvd
              have hqpos : 0 < q := by
                by_contra hqzero
                have : q = 0 := Nat.eq_zero_of_not_pos hqzero
                subst q
                simp at hq
              have hnq : n - (p - 1) = p * (q - 1) := by
                exact Nat.add_right_cancel (calc
                    n - (p - 1) + p = n + 1 := heq.symm
                    _ = p * q := hq
                    _ = p * (q - 1) + p := by
                      calc
                        p * q = p * ((q - 1) + 1) := by
                          rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
                        _ = p * (q - 1) + p := by ring)
              have hdiv₁ : (n + 1) / p = q := by
                rw [hq, mul_comm, Nat.mul_div_left _ hp]
              have hdiv₂ : (n - (p - 1)) / p = q - 1 := by
                rw [hnq, mul_comm, Nat.mul_div_left _ hp]
              rw [if_pos (by exact ⟨q - 1, hnq⟩),
                if_pos (by exact ⟨q, hq⟩), hdiv₁, hdiv₂]
              rw [show q = (q - 1) + 1 by omega]
              simp
            · have hndvd' : ¬p ∣ n - (p - 1) := by
                intro h
                apply hdvd
                rw [heq]
                exact dvd_add h (dvd_refl p)
              simp [hdvd, hndvd']

lemma tsAdd_tsOfNatDigits (n : Nat) (xs ys : List Nat) :
    tsAdd n (tsOfNatDigits n xs) (tsOfNatDigits n ys) =
      tsOfNatDigits n (digitAdd xs ys) := by
  apply Array.ext
  · simp [tsAdd, tsOfNatDigits]
  · intro i hi₁ hi₂
    have hi : i < n := by simpa [tsAdd] using hi₁
    have hget :
        tsGet (tsAdd n (tsOfNatDigits n xs) (tsOfNatDigits n ys)) i =
          tsGet (tsOfNatDigits n (digitAdd xs ys)) i := by
      rw [tsGet_add _ _ hi, tsGet_tsOfNatDigits _ hi,
        tsGet_tsOfNatDigits _ hi, tsGet_tsOfNatDigits _ hi,
        getD_digitAdd]
      norm_cast
    simpa [tsGet, hi₁, hi₂] using hget

lemma tsOfNatDigits_nil (n : Nat) :
    tsOfNatDigits n [] = tsZero n := by
  apply Array.ext
  · simp [tsOfNatDigits, tsZero]
  · intro i hi₁ hi₂
    simp [tsOfNatDigits, tsZero]

lemma tsScale_tsOfNatDigits (n c : Nat) (xs : List Nat) :
    tsScale n (c : Int) (tsOfNatDigits n xs) =
      tsOfNatDigits n (digitScale c xs) := by
  apply Array.ext
  · simp [tsScale, tsOfNatDigits]
  · intro i hi₁ hi₂
    have hi : i < n := by simpa [tsScale] using hi₁
    have hget :
        tsGet (tsScale n (c : Int) (tsOfNatDigits n xs)) i =
          tsGet (tsOfNatDigits n (digitScale c xs)) i := by
      rw [tsGet_scale _ _ hi, tsGet_tsOfNatDigits _ hi,
        tsGet_tsOfNatDigits _ hi, getD_digitScale]
      norm_cast
    simpa [tsGet, hi₁, hi₂] using hget

lemma tsShift_tsOfNatDigits (n s : Nat) (xs : List Nat) :
    tsShift n s (tsOfNatDigits n xs) =
      tsOfNatDigits n (digitShift s xs) := by
  apply Array.ext
  · simp [tsShift, tsOfNatDigits]
  · intro i hi₁ hi₂
    have hi : i < n := by simpa [tsShift] using hi₁
    have hget :
        tsGet (tsShift n s (tsOfNatDigits n xs)) i =
          tsGet (tsOfNatDigits n (digitShift s xs)) i := by
      rw [tsGet_shift _ hi, tsGet_tsOfNatDigits _ hi,
        getD_digitShift]
      split
      · rw [tsGet_tsOfNatDigits _ (by omega)]
      · rfl
    simpa [tsGet, hi₁, hi₂] using hget

lemma tsExpand_tsOfNatDigits (n p : Nat) (hp : 0 < p) (xs : List Nat) :
    tsExpand n p (tsOfNatDigits n xs) =
      tsOfNatDigits n (digitExpand p xs) := by
  apply Array.ext
  · simp [tsExpand, tsOfNatDigits]
  · intro i hi₁ hi₂
    have hi : i < n := by simpa [tsExpand] using hi₁
    have hget :
        tsGet (tsExpand n p (tsOfNatDigits n xs)) i =
          tsGet (tsOfNatDigits n (digitExpand p xs)) i := by
      rw [tsGet_expand _ hi, tsGet_tsOfNatDigits _ hi,
        getD_digitExpand p hp]
      split
      · rw [tsGet_tsOfNatDigits _ (by
          exact lt_of_le_of_lt (Nat.div_le_self i p) hi)]
      · rfl
    simpa [tsGet, hi₁, hi₂] using hget

end Submission.Helpers
