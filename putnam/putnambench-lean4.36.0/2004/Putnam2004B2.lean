import Mathlib

open Nat Topology Filter
open scoped BigOperators

private lemma putnam_2004_b2_choose_bound (m n : ℕ) (hm : m > 0) (hn : n > 0) :
    ((m + n).choose m : ℚ) * (m : ℚ)^m * (n : ℚ)^n < ((m + n : ℕ) : ℚ)^(m+n) := by
  let N := m + n
  let term : ℕ → ℚ := fun k => (m : ℚ)^k * (n : ℚ)^(N - k) * (N.choose k : ℚ)
  have hmN : m ∈ Finset.range (N + 1) := by
    simp [N]
  have h0N : 0 ∈ Finset.range (N + 1) := by
    simp [N]
  have h0_ne_m : 0 ≠ m := by omega
  have hpos0 : 0 < term 0 := by
    simp [term, N]
    positivity
  have hnonneg : ∀ k ∈ Finset.range (N + 1), k ≠ m → 0 ≤ term k := by
    intro k hk hkne
    dsimp [term]
    positivity
  have hterm_lt_sum :
      term m < ∑ k ∈ Finset.range (N + 1), term k := by
    exact Finset.single_lt_sum h0_ne_m hmN h0N hpos0 hnonneg
  have hsum :
      (∑ k ∈ Finset.range (N + 1), term k) = ((N : ℚ) ^ N) := by
    simpa [term, N, Nat.cast_add] using (add_pow (m : ℚ) (n : ℚ) N).symm
  have hmterm :
      term m = (m : ℚ)^m * (n : ℚ)^n * ((m + n).choose m : ℚ) := by
    simp [term, N]
  have h := hterm_lt_sum.trans_eq hsum
  rw [hmterm] at h
  nlinarith

/--
Let $m$ and $n$ be positive integers. Show that $\frac{(m+n)!}{(m+n)^{m+n}}<\frac{m!}{m^m}\frac{n!}{n^n}$.
-/
theorem putnam_2004_b2
(m n : ℕ)
(mnpos : m > 0 ∧ n > 0)
: ((m + n)! / ((m + n) ^ (m + n) : ℚ)) < (((m)! / (m ^ m : ℚ)) * ((n)! / (n ^ n : ℚ))) :=
by
  have hm : 0 < m := mnpos.1
  have hn : 0 < n := mnpos.2
  have hchoose := putnam_2004_b2_choose_bound m n hm hn
  have hm_pow_pos : 0 < (m : ℚ)^m := by positivity
  have hn_pow_pos : 0 < (n : ℚ)^n := by positivity
  have hmn_pow_pos : 0 < ((m + n : ℕ) : ℚ)^(m+n) := by positivity
  have hm_fac_pos : 0 < ((m)! : ℚ) := by positivity
  have hn_fac_pos : 0 < ((n)! : ℚ) := by positivity
  have hchoose_eq : ((m + n).choose m : ℚ) = ((m + n)! : ℚ) / ((m)! * (n)! : ℚ) := by
    rw [Nat.cast_choose (K := ℚ) (a := m) (b := m + n) (by omega)]
    rw [Nat.add_sub_cancel_left]
  rw [hchoose_eq] at hchoose
  have hprod : ((m + n)! : ℚ) * ((m : ℚ)^m * (n : ℚ)^n) <
      ((m + n : ℕ) : ℚ)^(m+n) * ((m)! * (n)! : ℚ) := by
    have hmul := mul_lt_mul_of_pos_right hchoose (mul_pos hm_fac_pos hn_fac_pos)
    field_simp [ne_of_gt hm_fac_pos, ne_of_gt hn_fac_pos] at hmul
    nlinarith
  field_simp [ne_of_gt hmn_pow_pos, ne_of_gt hm_pow_pos, ne_of_gt hn_pow_pos]
  norm_num [Nat.cast_add] at hprod ⊢
  nlinarith
