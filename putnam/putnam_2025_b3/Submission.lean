import ChallengeDeps
import Submission.Helpers

open Finset

namespace Submission

/-- For `k ≥ 1` we have `k ≤ 2 * 3 ^ (k - 1)`, i.e. `k ≤ φ (3 ^ k)`. -/
lemma le_two_mul_three_pow_pred (k : ℕ) (hk : 1 ≤ k) : k ≤ 2 * 3 ^ (k - 1) := by
  have h : k - 1 < 3 ^ (k - 1) := Nat.lt_pow_self (n := k - 1) (a := 3) (by norm_num)
  omega

/-- For `j ≥ 1` we have `j ≤ 4 * 5 ^ (j - 1)`, i.e. `j ≤ φ (5 ^ j)`. -/
lemma le_four_mul_five_pow_pred (j : ℕ) (hj : 1 ≤ j) : j ≤ 4 * 5 ^ (j - 1) := by
  have h : j - 1 < 5 ^ (j - 1) := Nat.lt_pow_self (n := j - 1) (a := 5) (by norm_num)
  omega

/-- Key number-theoretic input: for every `N ≥ 2` the number `N` divides
`2025 ^ φ N - 15 ^ N`.  Writing `N = 3 ^ k * 5 ^ j * m` with `m` coprime to `15`, the
exponent `φ N` is large enough to produce the factors `3 ^ k` and `5 ^ j` out of `15 ^ φ N`,
while Euler's theorem together with `φ m ∣ φ N` produces `m` out of `135 ^ φ N - 1`. -/
lemma dvd_pow_sub_pow_totient (N : ℕ) (hN : 1 < N) :
    N ∣ 2025 ^ N.totient - 15 ^ N.totient := by
  have hNpos : 0 < N := by omega
  have hNne : N ≠ 0 := by omega
  -- decompose `N = 3 ^ k * 5 ^ j * m` with `m` coprime to `15`
  set k := N.factorization 3 with hk
  set j := N.factorization 5 with hj
  set m := N / (3 ^ k * 5 ^ j) with hm
  have h3dvd : 3 ^ k ∣ N := by
    rw [Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 3) hNne]
  have h5dvd : 5 ^ j ∣ N := by
    rw [Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) hNne]
  have hcop35 : Nat.Coprime (3 ^ k) (5 ^ j) :=
    (((Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num)).pow_left k).pow_right j
  have h35dvd : 3 ^ k * 5 ^ j ∣ N := hcop35.mul_dvd_of_dvd_of_dvd h3dvd h5dvd
  have hNeq : N = 3 ^ k * 5 ^ j * m := by
    rw [hm]
    exact (Nat.mul_div_cancel' h35dvd).symm
  -- `m` is coprime to `15`
  have hm3 : ¬ 3 ∣ m := by
    intro h3m
    have hdvd : 3 ^ (k + 1) ∣ N := by
      rw [hNeq, pow_succ, mul_assoc]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right h3m _)
    have := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 3) hNne).mp hdvd
    omega
  have hm5 : ¬ 5 ∣ m := by
    intro h5m
    have hdvd : 5 ^ (j + 1) ∣ N := by
      rw [hNeq, pow_succ]
      rw [show 3 ^ k * 5 ^ j * m = 5 ^ j * (3 ^ k * m) by ring]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right h5m _)
    have := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) hNne).mp hdvd
    omega
  have h3m : Nat.Coprime 3 m := (Nat.prime_three.coprime_iff_not_dvd).mpr hm3
  have h5m : Nat.Coprime 5 m := ((by norm_num : Nat.Prime 5).coprime_iff_not_dvd).mpr hm5
  -- the exponents `k` and `j` are at most `φ N`
  have hk_le : k ≤ N.totient := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · omega
    · have htot : (3 ^ k).totient ∣ N.totient := Nat.totient_dvd_of_dvd h3dvd
      have hle : (3 ^ k).totient ≤ N.totient :=
        Nat.le_of_dvd (Nat.totient_pos.mpr hNpos) htot
      have hval : (3 ^ k).totient = 2 * 3 ^ (k - 1) := by
        rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 3) hkpos]
        norm_num
        ring
      have hb := le_two_mul_three_pow_pred k hkpos
      omega
  have hj_le : j ≤ N.totient := by
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · omega
    · have htot : (5 ^ j).totient ∣ N.totient := Nat.totient_dvd_of_dvd h5dvd
      have hle : (5 ^ j).totient ≤ N.totient :=
        Nat.le_of_dvd (Nat.totient_pos.mpr hNpos) htot
      have hval : (5 ^ j).totient = 4 * 5 ^ (j - 1) := by
        rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 5) hjpos]
        norm_num
        ring
      have hb := le_four_mul_five_pow_pred j hjpos
      omega
  -- Euler's theorem produces the factor `m` from `135 ^ φ N - 1`
  have h135m : Nat.Coprime 135 m := by
    have h : Nat.Coprime (3 ^ 3 * 5) m := by
      rw [Nat.coprime_mul_iff_left]
      exact ⟨h3m.pow_left 3, h5m⟩
    rwa [show (3 : ℕ) ^ 3 * 5 = 135 by norm_num] at h
  have hmdvdN : m ∣ N := by
    rw [hNeq]
    exact dvd_mul_left m _
  have hphim : m.totient ∣ N.totient := Nat.totient_dvd_of_dvd hmdvdN
  have hm_euler : m ∣ 135 ^ N.totient - 1 := by
    have heul : 135 ^ m.totient ≡ 1 [MOD m] := Nat.ModEq.pow_totient h135m
    obtain ⟨t, ht⟩ := hphim
    have hpow : 135 ^ N.totient = (135 ^ m.totient) ^ t := by
      rw [ht, pow_mul]
    rw [hpow]
    have h1 : (1 : ℕ) ≡ (135 ^ m.totient) ^ t [MOD m] := by
      simpa using (heul.pow t).symm
    have hpos : (1 : ℕ) ≤ (135 ^ m.totient) ^ t :=
      Nat.one_le_pow t (135 ^ m.totient) (by positivity)
    exact (Nat.modEq_iff_dvd' hpos).mp h1
  -- `3 ^ k * 5 ^ j` divides `15 ^ φ N`
  have hA3 : 3 ^ k ∣ 15 ^ N.totient := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num, mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 hk_le) _
  have hA5 : 5 ^ j ∣ 15 ^ N.totient := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num, mul_pow]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 5 hj_le) _
  have hA : 3 ^ k * 5 ^ j ∣ 15 ^ N.totient := hcop35.mul_dvd_of_dvd_of_dvd hA3 hA5
  have hcop : Nat.Coprime (3 ^ k * 5 ^ j) m := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨h3m.pow_left k, h5m.pow_left j⟩
  -- combine
  have hfinal : N ∣ 15 ^ N.totient * (135 ^ N.totient - 1) := by
    conv_lhs => rw [hNeq]
    exact hcop.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left hA _)
      (dvd_mul_of_dvd_right hm_euler _)
  have hmain : 2025 ^ N.totient - 15 ^ N.totient
      = 15 ^ N.totient * (135 ^ N.totient - 1) := by
    rw [show (2025 : ℕ) = 15 * 135 by norm_num, mul_pow, Nat.mul_sub_left_distrib, mul_one]
  rwa [hmain]

/--
Suppose $S$ is a nonempty set of positive integers with the property that if $n$ is in $S$,
then every positive divisor of $2025^n - 15^n$ is in $S$. Must $S$ contain all positive integers?
-/
theorem putnam_2025_b3 :
    ((True) : Prop ) ↔
    ∀ S : Set ℕ,
      S.Nonempty →
      (∀ n ∈ S, 0 < n) →
      (∀ n ∈ S, ∀ d : ℕ, 0 < d → d ∣ (2025 ^ n - 15 ^ n) → d ∈ S) →
      S = {n : ℕ | 0 < n} := by
  refine ⟨fun _ => ?_, fun _ => trivial⟩
  intro S hne hpos hclo
  -- `1 ∈ S`, since `1` divides every `2025 ^ n - 15 ^ n`
  have h1 : (1 : ℕ) ∈ S := by
    obtain ⟨n, hn⟩ := hne
    exact hclo n hn 1 Nat.one_pos (one_dvd _)
  -- strong induction: all positive integers lie in `S`
  have key : ∀ N : ℕ, 0 < N → N ∈ S := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro hN
      rcases eq_or_lt_of_le (show 1 ≤ N by omega) with hN1 | hN2
      · rw [← hN1]; exact h1
      · have hφpos : 0 < N.totient := Nat.totient_pos.mpr hN
        have hφlt : N.totient < N := Nat.totient_lt N hN2
        have hφS : N.totient ∈ S := ih N.totient hφlt hφpos
        exact hclo N.totient hφS N hN (dvd_pow_sub_pow_totient N hN2)
  ext N
  exact ⟨fun h => hpos N h, fun h => key N h⟩

end Submission
