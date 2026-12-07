import Mathlib

open Filter Topology Set

-- 1990
/--
For a positive integer $n$, define $d(n)$ to be the sum of the digits of $n$ when written in binary (for example, $d(13) = 1+1+0+1=3)$. Let
\[
S = \sum_{k=1}^{2020} (-1)^{d(k)} k^3.
\]
Determine $S$ modulo 2020.
-/
theorem putnam_2020_b1
(d : ℕ → ℕ)
(S : ℤ)
(hd : d = fun n : ℕ => ∑ i : Fin (Nat.digits 2 n).length, (Nat.digits 2 n)[i]!)
(hS : S = ∑ k : Icc 1 2020, ((-1 : ℤ)^(d k))*(k : ℤ)^3)
: S % 2020 = ((1990) : ℕ ) := by
  subst d
  subst S
  have h_digit_sum (n : ℕ) :
      (∑ i : Fin (Nat.digits 2 n).length, (Nat.digits 2 n)[i]!) =
        (Nat.digits 2 n).sum := by
    rw [← List.sum_ofFn (f := fun i : Fin (Nat.digits 2 n).length => (Nat.digits 2 n)[i]!)]
    congr 1
    ext i
    simp
  simp_rw [h_digit_sum]
  let tau : ℕ → ℤ := fun n => (-1 : ℤ) ^ (Nat.digits 2 n).sum
  change (∑ k : Icc 1 2020, tau (k : ℕ) * ((k : ℕ) : ℤ) ^ 3) % 2020 = 1990
  have tau_two_mul (n : ℕ) : tau (2 * n) = tau n := by
    unfold tau
    by_cases hn : n = 0
    · simp [hn]
    · have h : Nat.digits 2 (0 + 2 * n) = 0 :: Nat.digits 2 n := by
        rw [Nat.digits_add 2 one_lt_two 0 n (by norm_num)]
        exact Or.inr hn
      simpa [two_mul] using congrArg (fun L : List ℕ => (-1 : ℤ) ^ L.sum) h
  have tau_two_mul_add_one (n : ℕ) : tau (2 * n + 1) = -tau n := by
    unfold tau
    have h : (Nat.digits 2 (2 * n + 1)).sum = (Nat.digits 2 n).sum + 1 := by
      have hdigits : Nat.digits 2 (1 + 2 * n) = 1 :: Nat.digits 2 n := by
        rw [Nat.digits_add 2 one_lt_two 1 n (by norm_num)]
        exact Or.inl (by norm_num)
      have hsum := congrArg List.sum hdigits
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, two_mul] using hsum
    rw [h, pow_succ]
    ring
  have tau_pow_mul_add :
      ∀ m q r : ℕ, r < 2 ^ m → tau (2 ^ m * q + r) = tau q * tau r := by
    intro m
    induction m with
    | zero =>
        intro q r hr
        interval_cases r
        simp [tau]
    | succ m ih =>
        intro q r hr
        have hrdiv : r / 2 < 2 ^ m := by
          rw [pow_succ'] at hr
          omega
        have hdecomp : 2 ^ (m + 1) * q + r = 2 * (2 ^ m * q + r / 2) + r % 2 := by
          rw [pow_succ']
          have hdm := Nat.div_add_mod r 2
          ring_nf
          omega
        have hrdecomp : r = 2 * (r / 2) + r % 2 := (Nat.div_add_mod r 2).symm
        have hmod : r % 2 = 0 ∨ r % 2 = 1 := by omega
        cases hmod with
        | inl h0 =>
            calc
              tau (2 ^ (m + 1) * q + r)
                  = tau (2 * (2 ^ m * q + r / 2)) := by rw [hdecomp, h0, add_zero]
              _ = tau (2 ^ m * q + r / 2) := tau_two_mul _
              _ = tau q * tau (r / 2) := ih q (r / 2) hrdiv
              _ = tau q * tau r := by
                  have ht : tau r = tau (r / 2) := by
                    conv_lhs => rw [hrdecomp, h0, add_zero, tau_two_mul]
                  rw [ht]
        | inr h1 =>
            calc
              tau (2 ^ (m + 1) * q + r)
                  = tau (2 * (2 ^ m * q + r / 2) + 1) := by rw [hdecomp, h1]
              _ = -tau (2 ^ m * q + r / 2) := tau_two_mul_add_one _
              _ = -(tau q * tau (r / 2)) := by rw [ih q (r / 2) hrdiv]
              _ = tau q * tau r := by
                  have ht : tau r = -tau (r / 2) := by
                    conv_lhs => rw [hrdecomp, h1, tau_two_mul_add_one]
                  rw [ht]
                  ring
  let f : ℕ → ℤ := fun k => tau k * (k : ℤ) ^ 3
  have h_subtype :
      (∑ k : Icc 1 2020, tau (k : ℕ) * ((k : ℕ) : ℤ) ^ 3) =
        ∑ k ∈ Finset.Icc 1 2020, f k := by
    exact (Finset.sum_subtype (s := Finset.Icc 1 2020)
      (p := fun k : ℕ => k ∈ Icc 1 2020)
      (f := f) (by intro k; simp)).symm
  rw [h_subtype]
  have h_range :
      (∑ k ∈ Finset.Icc 1 2020, f k) = ∑ k ∈ Finset.range 2021, f k := by
    rw [← Finset.Ico_add_one_right_eq_Icc 1 2020]
    rw [Finset.sum_Ico_eq_sum_range]
    rw [Finset.sum_range_succ']
    simp [f, Nat.add_comm]
  rw [h_range]
  have h_block (q : ℕ) : (∑ r ∈ Finset.range 16, f (16 * q + r)) = 0 := by
    calc
      (∑ r ∈ Finset.range 16, f (16 * q + r))
          = ∑ r ∈ Finset.range 16,
              (tau q * tau r) * ((16 * q + r : ℕ) : ℤ) ^ 3 := by
              refine Finset.sum_congr rfl ?_
              intro r hr
              have harg : 16 * q + r = 2 ^ 4 * q + r := by norm_num
              simp [f, harg, tau_pow_mul_add 4 q r (by simpa using hr)]
      _ = tau q * (∑ r ∈ Finset.range 16, tau r * ((16 * q + r : ℕ) : ℤ) ^ 3) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro r hr
              ring
      _ = 0 := by
              rw [show (∑ r ∈ Finset.range 16,
                    tau r * ((16 * q + r : ℕ) : ℤ) ^ 3) = 0 by
                norm_num [Finset.sum_range_succ, tau, tau_two_mul, tau_two_mul_add_one]
                ring_nf]
              ring
  have h_split :
      ∀ n : ℕ, (∑ k ∈ Finset.range (16 * n), f k) =
        ∑ q ∈ Finset.range n, ∑ r ∈ Finset.range 16, f (16 * q + r) := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        have hmul : 16 * (n + 1) = 16 * n + 16 := by omega
        rw [hmul, Finset.sum_range_add, ih]
        rw [Finset.sum_range_succ
          (fun q => ∑ r ∈ Finset.range 16, f (16 * q + r)) n]
  have h_first : (∑ k ∈ Finset.range 2016, f k) = 0 := by
    rw [show 2016 = 16 * 126 by norm_num, h_split]
    exact Finset.sum_eq_zero (fun q hq => h_block q)
  have ht126 : tau 126 = 1 := by
    have h0 : 126 = 2 * 63 := by norm_num
    rw [h0, tau_two_mul]
    have h1 : 63 = 2 * 31 + 1 := by norm_num
    rw [h1, tau_two_mul_add_one]
    have h2 : 31 = 2 * 15 + 1 := by norm_num
    rw [h2, tau_two_mul_add_one]
    have h3 : 15 = 2 * 7 + 1 := by norm_num
    rw [h3, tau_two_mul_add_one]
    have h4 : 7 = 2 * 3 + 1 := by norm_num
    rw [h4, tau_two_mul_add_one]
    have h5 : 3 = 2 * 1 + 1 := by norm_num
    rw [h5, tau_two_mul_add_one]
    have h6 : 1 = 2 * 0 + 1 := by norm_num
    rw [h6, tau_two_mul_add_one]
    simp [tau]
  have ht2016 : tau 2016 = 1 := by
    have h : 2016 = 2 ^ 4 * 126 + 0 := by norm_num
    rw [h, tau_pow_mul_add 4 126 0 (by norm_num), ht126]
    simp [tau]
  have ht2017 : tau 2017 = -1 := by
    have h : 2017 = 2 ^ 4 * 126 + 1 := by norm_num
    rw [h, tau_pow_mul_add 4 126 1 (by norm_num), ht126]
    have h1 : 1 = 2 * 0 + 1 := by norm_num
    rw [h1, tau_two_mul_add_one]
    simp [tau]
  have ht2018 : tau 2018 = -1 := by
    have h : 2018 = 2 ^ 4 * 126 + 2 := by norm_num
    rw [h, tau_pow_mul_add 4 126 2 (by norm_num), ht126]
    have h2 : 2 = 2 * 1 := by norm_num
    rw [h2, tau_two_mul]
    have h1 : 1 = 2 * 0 + 1 := by norm_num
    rw [h1, tau_two_mul_add_one]
    simp [tau]
  have ht2019 : tau 2019 = 1 := by
    have h : 2019 = 2 ^ 4 * 126 + 3 := by norm_num
    rw [h, tau_pow_mul_add 4 126 3 (by norm_num), ht126]
    have h3 : 3 = 2 * 1 + 1 := by norm_num
    rw [h3, tau_two_mul_add_one]
    have h1 : 1 = 2 * 0 + 1 := by norm_num
    rw [h1, tau_two_mul_add_one]
    simp [tau]
  have ht2020 : tau 2020 = -1 := by
    have h : 2020 = 2 ^ 4 * 126 + 4 := by norm_num
    rw [h, tau_pow_mul_add 4 126 4 (by norm_num), ht126]
    have h4 : 4 = 2 * 2 := by norm_num
    rw [h4, tau_two_mul]
    have h2 : 2 = 2 * 1 := by norm_num
    rw [h2, tau_two_mul]
    have h1 : 1 = 2 * 0 + 1 := by norm_num
    rw [h1, tau_two_mul_add_one]
    simp [tau]
  have h_tail : (∑ k ∈ Finset.Ico 2016 2021, f k) % 2020 = 1990 := by
    rw [Finset.sum_Ico_eq_sum_range]
    norm_num [Finset.sum_range_succ, f, ht2016, ht2017, ht2018, ht2019, ht2020]
  rw [← Finset.sum_range_add_sum_Ico f (by norm_num : 2016 ≤ 2021), h_first]
  simpa using h_tail
