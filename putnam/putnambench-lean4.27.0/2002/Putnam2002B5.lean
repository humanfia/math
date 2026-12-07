import Mathlib

open Nat Set Topology Filter

private def putnam_2002_b5_N (A r : ℕ) : ℕ :=
  A ^ (2 * r) * (A + 1) ^ (2 * r)

private def putnam_2002_b5_base (A r i : ℕ) : ℕ :=
  A ^ (r + i) * (A + 1) ^ (r - i)

private def putnam_2002_b5_quot (A r i : ℕ) : ℕ :=
  A ^ (r - i) * (A + 1) ^ (r + i)

private lemma putnam_2002_b5_pow_succ_lt_two_mul_pow
    {A k : ℕ} (hApos : 0 < A) (hA : 2 ^ k < A) :
    (A + 1) ^ k < 2 * A ^ k := by
  cases k with
  | zero => simp
  | succ k =>
      have htail_le :
          (∑ m ∈ Finset.range (k + 1), A ^ m * Nat.choose (k + 1) m) ≤
            A ^ k * (∑ m ∈ Finset.range (k + 1), Nat.choose (k + 1) m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum ?_
        intro m hm
        have hmle : m ≤ k := by
          exact Nat.le_of_lt_succ (Finset.mem_range.mp hm)
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hApos hmle)
      have hsum_tail_le :
          (∑ m ∈ Finset.range (k + 1), Nat.choose (k + 1) m) ≤ 2 ^ (k + 1) := by
        have hsum := Nat.sum_range_choose (k + 1)
        rw [Finset.sum_range_succ] at hsum
        rw [← hsum]
        exact Nat.le_add_right _ _
      have htail_lt :
          (∑ m ∈ Finset.range (k + 1), A ^ m * Nat.choose (k + 1) m) < A ^ (k + 1) := by
        refine lt_of_le_of_lt htail_le ?_
        calc
          A ^ k * (∑ m ∈ Finset.range (k + 1), Nat.choose (k + 1) m) ≤
              A ^ k * 2 ^ (k + 1) := Nat.mul_le_mul_left _ hsum_tail_le
          _ < A ^ k * A := Nat.mul_lt_mul_of_pos_left hA (Nat.pow_pos (n := k) hApos)
          _ = A ^ (k + 1) := by rw [pow_succ]
      have hpos : 0 < A ^ (k + 1) := Nat.pow_pos (n := k + 1) hApos
      rw [add_pow]
      simp only [one_pow, mul_one]
      rw [Finset.sum_range_succ]
      simp [Nat.choose_self]
      omega

private lemma putnam_2002_b5_base_mul_quot {A r i : ℕ} (hi : i ≤ r) :
    putnam_2002_b5_base A r i * putnam_2002_b5_quot A r i =
      putnam_2002_b5_N A r := by
  unfold putnam_2002_b5_base putnam_2002_b5_quot putnam_2002_b5_N
  have h1 : r + i + (r - i) = 2 * r := by omega
  have h2 : r - i + (r + i) = 2 * r := by omega
  calc
    (A ^ (r + i) * (A + 1) ^ (r - i)) *
        (A ^ (r - i) * (A + 1) ^ (r + i))
        = (A ^ (r + i) * A ^ (r - i)) *
            ((A + 1) ^ (r - i) * (A + 1) ^ (r + i)) := by ac_rfl
    _ = A ^ ((r + i) + (r - i)) * (A + 1) ^ ((r - i) + (r + i)) := by
          rw [← pow_add, ← pow_add]
    _ = A ^ (2 * r) * (A + 1) ^ (2 * r) := by rw [h1, h2]

private lemma putnam_2002_b5_base_le_quot {A r i : ℕ} (hi : i ≤ r) :
    putnam_2002_b5_base A r i ≤ putnam_2002_b5_quot A r i := by
  unfold putnam_2002_b5_base putnam_2002_b5_quot
  have hri : r + i = (r - i) + 2 * i := by omega
  calc
    A ^ (r + i) * (A + 1) ^ (r - i)
        = (A ^ (r - i) * (A + 1) ^ (r - i)) * A ^ (2 * i) := by
          rw [hri, pow_add]
          ac_rfl
    _ ≤ (A ^ (r - i) * (A + 1) ^ (r - i)) * (A + 1) ^ (2 * i) := by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ A) _)
    _ = A ^ (r - i) * (A + 1) ^ (r + i) := by
          rw [hri, pow_add]
          ac_rfl

private lemma putnam_2002_b5_quot_lt_two_base {A r i : ℕ} (hApos : 0 < A) (hi : i ≤ r)
    (hpow : (A + 1) ^ (2 * i) < 2 * A ^ (2 * i)) :
    putnam_2002_b5_quot A r i < 2 * putnam_2002_b5_base A r i := by
  unfold putnam_2002_b5_base putnam_2002_b5_quot
  have hri : r + i = (r - i) + 2 * i := by omega
  have hcommon : 0 < A ^ (r - i) * (A + 1) ^ (r - i) := by positivity
  calc
    A ^ (r - i) * (A + 1) ^ (r + i)
        = (A ^ (r - i) * (A + 1) ^ (r - i)) * (A + 1) ^ (2 * i) := by
          rw [hri, pow_add]
          ac_rfl
    _ < (A ^ (r - i) * (A + 1) ^ (r - i)) * (2 * A ^ (2 * i)) := by
          exact Nat.mul_lt_mul_of_pos_left hpow hcommon
    _ = 2 * (A ^ (r + i) * (A + 1) ^ (r - i)) := by
          rw [hri, pow_add]
          ac_rfl

private lemma putnam_2002_b5_base_strictAnti {A r i j : ℕ} (hApos : 0 < A)
    (hij : i < j) (hj : j ≤ r) :
    putnam_2002_b5_base A r j < putnam_2002_b5_base A r i := by
  unfold putnam_2002_b5_base
  have hA_lt : A < A + 1 := Nat.lt_succ_self A
  have hdpos : j - i ≠ 0 := by omega
  have hpow : A ^ (j - i) < (A + 1) ^ (j - i) := Nat.pow_lt_pow_left hA_lt hdpos
  have hcommon : 0 < A ^ (r + i) * (A + 1) ^ (r - j) := by positivity
  have hri : r - i = (r - j) + (j - i) := by omega
  have hrj : r + j = (r + i) + (j - i) := by omega
  calc
    A ^ (r + j) * (A + 1) ^ (r - j)
        = (A ^ (r + i) * (A + 1) ^ (r - j)) * A ^ (j - i) := by
          rw [hrj, pow_add]
          ac_rfl
    _ < (A ^ (r + i) * (A + 1) ^ (r - j)) * (A + 1) ^ (j - i) := by
          exact Nat.mul_lt_mul_of_pos_left hpow hcommon
    _ = A ^ (r + i) * ((A + 1) ^ (r - j) * (A + 1) ^ (j - i)) := by ac_rfl
    _ = A ^ (r + i) * (A + 1) ^ ((r - j) + (j - i)) := by
          rw [← pow_add (A + 1) (r - j) (j - i)]
    _ = A ^ (r + i) * (A + 1) ^ (r - i) := by rw [← hri]

private lemma putnam_2002_b5_digits_of_base_quot
    {b q n : ℕ} (hb : 1 < b) (hbq : b ≤ q) (hq : q < 2 * b) (hn : n = b * q + 1) :
    (Nat.digits b n).length = 3 ∧ List.Palindrome (Nat.digits b n) := by
  let c := q - b
  have hc : c < b := by
    dsimp [c]
    omega
  have hn_digits : n = Nat.ofDigits b [1, c, 1] := by
    rw [hn]
    dsimp [c]
    simp [Nat.ofDigits]
    rw [Nat.sub_add_cancel hbq]
    omega
  have hdigits : Nat.digits b n = [1, c, 1] := by
    rw [hn_digits]
    refine Nat.digits_ofDigits b hb [1, c, 1] ?_ ?_
    · intro l hl
      simp at hl
      rcases hl with rfl | h
      · exact hb
      rcases h with rfl | rfl
      · exact hc
      · exact hb
    · intro hne
      simp
  constructor
  · rw [hdigits]
    simp
  · rw [hdigits]
    simpa using List.Palindrome.cons_concat 1 (List.Palindrome.singleton c)

/--
A palindrome in base $b$ is a positive integer whose base-$b$
digits read the same backwards and forwards; for example,
$2002$ is a 4-digit palindrome in base 10. Note that 200 is not
a palindrome in base 10, but it is the 3-digit palindrome
242 in base 9, and 404 in base 7. Prove that there is an integer
which is a 3-digit palindrome in base $b$ for at least 2002
different values of $b$.
-/
theorem putnam_2002_b5
: ∃ n : ℕ, {b : ℕ | b ≥ 1 ∧ (Nat.digits b n).length = 3 ∧ List.Palindrome (Nat.digits b n)}.ncard ≥ 2002 :=
by
  let r : ℕ := 2001
  let A : ℕ := 2 ^ (2 * r + 1)
  let n : ℕ := putnam_2002_b5_N A r + 1
  refine ⟨n, ?_⟩
  let S : Set ℕ :=
    {b : ℕ | b ≥ 1 ∧ (Nat.digits b n).length = 3 ∧ List.Palindrome (Nat.digits b n)}
  change 2002 ≤ S.ncard
  have hSfinite : S.Finite := by
    refine (Set.finite_Iic (max n 1)).subset ?_
    intro b hb
    dsimp [S] at hb
    rcases hb with ⟨hbge, hlen, _hpal⟩
    simp only [Set.mem_Iic]
    by_cases hbgt : 1 < b
    · have hlen_gt : 1 < (Nat.digits b n).length := by
        rw [hlen]
        norm_num
      have hb_le_n : b ≤ n := by
        simpa using (Nat.lt_digits_length_iff hbgt n).1 hlen_gt
      exact hb_le_n.trans (Nat.le_max_left _ _)
    · have hb_le_one : b ≤ 1 := by omega
      exact hb_le_one.trans (Nat.le_max_right _ _)
  refine Set.le_ncard_of_inj_on_range (s := S) (fun i => putnam_2002_b5_base A r i) ?_ ?_
    hSfinite
  · intro i hi
    have hi_r : i ≤ r := by
      dsimp [r] at hi ⊢
      omega
    have hApos : 0 < A := by
      dsimp [A]
      positivity
    have hAgt : 1 < A := by
      dsimp [A]
      exact Nat.one_lt_pow (n := 2 * r + 1) (by omega) (by norm_num : 1 < (2 : ℕ))
    have hbgt : 1 < putnam_2002_b5_base A r i := by
      unfold putnam_2002_b5_base
      have hpowA : 1 < A ^ (r + i) := Nat.one_lt_pow (n := r + i) (by omega) hAgt
      have hfactor : 0 < (A + 1) ^ (r - i) := by positivity
      exact hpowA.trans_le (Nat.le_mul_of_pos_right _ hfactor)
    have hpowlt : (A + 1) ^ (2 * i) < 2 * A ^ (2 * i) := by
      refine putnam_2002_b5_pow_succ_lt_two_mul_pow hApos ?_
      dsimp [A]
      exact Nat.pow_lt_pow_right (by norm_num : 1 < (2 : ℕ)) (by dsimp [r] at hi ⊢; omega)
    have hbq : putnam_2002_b5_base A r i ≤ putnam_2002_b5_quot A r i :=
      putnam_2002_b5_base_le_quot hi_r
    have hq : putnam_2002_b5_quot A r i < 2 * putnam_2002_b5_base A r i :=
      putnam_2002_b5_quot_lt_two_base hApos hi_r hpowlt
    have hn_base : n = putnam_2002_b5_base A r i * putnam_2002_b5_quot A r i + 1 := by
      dsimp [n]
      rw [← putnam_2002_b5_base_mul_quot (A := A) (r := r) (i := i) hi_r]
    have hdigits := putnam_2002_b5_digits_of_base_quot hbgt hbq hq hn_base
    have hbge : putnam_2002_b5_base A r i ≥ 1 :=
      Nat.succ_le_of_lt (Nat.lt_of_lt_of_le zero_lt_one hbgt.le)
    dsimp [S]
    exact ⟨hbge, hdigits.1, hdigits.2⟩
  · intro i hi j hj heq
    have hApos : 0 < A := by
      dsimp [A]
      positivity
    by_cases hij : i < j
    · have hjr : j ≤ r := by
        dsimp [r] at hj ⊢
        omega
      have hlt := putnam_2002_b5_base_strictAnti (A := A) (r := r) hApos hij hjr
      exact (hlt.ne heq.symm).elim
    · by_cases hji : j < i
      · have hir : i ≤ r := by
          dsimp [r] at hi ⊢
          omega
        have hlt := putnam_2002_b5_base_strictAnti (A := A) (r := r) hApos hji hir
        exact (hlt.ne heq).elim
      · omega
