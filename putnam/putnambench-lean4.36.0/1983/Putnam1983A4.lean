import Mathlib

open Nat

private lemma putnam_1983_a4_lucas (a b : ℕ) :
    (choose (3 * a + 2) (3 * b + 2) : ℤ) ≡ (choose a b : ℤ) [ZMOD 3] := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h :=
    Choose.choose_modEq_choose_mod_mul_choose_div
      (n := 3 * a + 2) (k := 3 * b + 2) (p := 3)
  have ha1 : (3 * a + 2) % 3 = 2 := by omega
  have hb1 : (3 * b + 2) % 3 = 2 := by omega
  have ha2 : (3 * a + 2) / 3 = a := by omega
  have hb2 : (3 * b + 2) / 3 = b := by omega
  simpa [ha1, hb1, ha2, hb2] using h

private lemma putnam_1983_a4_alt_sum (k : ℕ) (hk : k > 0) :
    (∑ b ∈ Finset.range (2 * k - 1),
        ((-1 : ℤ) ^ b * choose (2 * k - 1) b : ℤ)) = 1 := by
  have h :=
    Int.alternating_sum_range_choose_eq_choose (n := 2 * k - 2) (m := 2 * k - 2)
  have hrange : 2 * k - 2 + 1 = 2 * k - 1 := by omega
  have hchoose : (2 * k - 2).choose (2 * k - 2) = 1 := by simp
  have hpow : ((-1 : ℤ) ^ (2 * k - 2)) = 1 := by
    have htwo : 2 * k - 2 = 2 * (k - 1) := by omega
    rw [htwo, pow_mul]
    norm_num
  simpa [hrange, hchoose, hpow] using h

/--
Prove that for $m = 5 \pmod 6$,
\[
\binom{m}{2} - \binom{m}{5} + \binom{m}{8} - \binom{m}{11} + ... - \binom{m}{m-6} + \binom{m}{m-3} \neq 0.
\]
-/
theorem putnam_1983_a4
(k m : ℕ)
(S : ℤ)
(kpos : k > 0)
(hm : m = 6 * k - 1)
(hS : S = ∑ j ∈ Finset.Icc 1 (2 * k - 1), (-1 : ℤ) ^ (j + 1) * choose m (3 * j - 1))
: (S ≠ 0) :=
by
  have hm' : m = 3 * (2 * k - 1) + 2 := by omega
  have hsum_mod :
      (∑ j ∈ Finset.Icc 1 (2 * k - 1),
          ((-1 : ℤ) ^ (j + 1) * choose m (3 * j - 1) : ℤ)) ≡ 1 [ZMOD 3] := by
    calc
      (∑ j ∈ Finset.Icc 1 (2 * k - 1),
          ((-1 : ℤ) ^ (j + 1) * choose m (3 * j - 1) : ℤ)) =
          ∑ b ∈ Finset.range (2 * k - 1),
            ((-1 : ℤ) ^ ((b + 1) + 1) * choose m (3 * (b + 1) - 1) : ℤ) := by
            rw [← Finset.Ico_add_one_right_eq_Icc (1 : ℕ) (2 * k - 1)]
            rw [Finset.sum_Ico_eq_sum_range]
            simp [Nat.add_comm]
      _ ≡ ∑ b ∈ Finset.range (2 * k - 1),
            ((-1 : ℤ) ^ b * choose (2 * k - 1) b : ℤ) [ZMOD 3] := by
            apply Int.ModEq.sum
            intro b hb
            have hsign : ((-1 : ℤ) ^ ((b + 1) + 1)) = (-1 : ℤ) ^ b := by
              rw [show (b + 1) + 1 = b + 2 by omega]
              rw [pow_add]
              norm_num
            have hidx : 3 * (b + 1) - 1 = 3 * b + 2 := by omega
            rw [hsign, hm', hidx]
            exact (Int.ModEq.refl (n := 3) ((-1 : ℤ) ^ b)).mul
              (putnam_1983_a4_lucas (2 * k - 1) b)
      _ ≡ 1 [ZMOD 3] := by
            rw [putnam_1983_a4_alt_sum k kpos]
  have hSmod : S ≡ 1 [ZMOD 3] := by
    rw [hS]
    exact hsum_mod
  intro hzero
  have hbad : (0 : ℤ) ≡ 1 [ZMOD 3] := by simpa [hzero] using hSmod
  norm_num [Int.ModEq] at hbad
