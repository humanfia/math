import Mathlib

private lemma putnam_2018_b3_two_pow_sub_one_dvd_iff (a b : ℕ) :
    2 ^ a - 1 ∣ 2 ^ b - 1 ↔ a ∣ b := by
  constructor
  · intro h
    have hgcd_left : (2 ^ a - 1).gcd (2 ^ b - 1) = 2 ^ a - 1 := Nat.gcd_eq_left h
    have hsub : 2 ^ (a.gcd b) - 1 = 2 ^ a - 1 := by
      rw [← Nat.pow_sub_one_gcd_pow_sub_one, hgcd_left]
    have hpow : 2 ^ (a.gcd b) = 2 ^ a := by
      have hle1 : 1 ≤ 2 ^ (a.gcd b) := Nat.one_le_two_pow
      have hle2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      omega
    have hgcd : a.gcd b = a := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow
    exact Nat.gcd_eq_left_iff_dvd.mp hgcd
  · intro h
    exact Nat.pow_sub_one_dvd_pow_sub_one 2 h

private lemma putnam_2018_b3_two_pow_sub_two_eq (a : ℕ) (ha : 0 < a) :
    2 ^ a - 2 = 2 * (2 ^ (a - 1) - 1) := by
  have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
    calc
      2 ^ a = 2 ^ ((a - 1) + 1) := by rw [Nat.sub_add_cancel ha]
      _ = 2 * 2 ^ (a - 1) := by rw [pow_succ, mul_comm]
  rw [hpow]
  have hle : 1 ≤ 2 ^ (a - 1) := Nat.one_le_two_pow
  omega

private lemma putnam_2018_b3_dvd_two_pow_self_iff_exists {a : ℕ} :
    a ∣ 2 ^ a ↔ ∃ k, a = 2 ^ k := by
  constructor
  · intro h
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp h with ⟨k, _hk_le, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    exact pow_dvd_pow 2 (Nat.le_of_lt (Nat.lt_pow_self (n := k) (a := 2) (by norm_num)))

private lemma putnam_2018_b3_third_reduces {k : ℕ} (hkpos : 0 < k)
    (h3 : ((2 ^ k : ℤ) - 2) ∣ ((2 ^ (2 ^ k) : ℤ) - 2)) :
    2 ^ (k - 1) - 1 ∣ 2 ^ (2 ^ k - 1) - 1 := by
  have hle2n : (2 : ℕ) ≤ 2 ^ k := by
    exact Nat.succ_le_of_lt (Nat.one_lt_two_pow (ne_of_gt hkpos))
  have hle2pow : (2 : ℕ) ≤ 2 ^ (2 ^ k) := by
    exact Nat.succ_le_of_lt (Nat.one_lt_two_pow (ne_of_gt (Nat.two_pow_pos k)))
  have h3nat : 2 ^ k - 2 ∣ 2 ^ (2 ^ k) - 2 := by
    rw [← Int.natCast_dvd_natCast]
    rw [Nat.cast_sub hle2n, Nat.cast_sub hle2pow]
    exact h3
  rw [putnam_2018_b3_two_pow_sub_two_eq k hkpos,
    putnam_2018_b3_two_pow_sub_two_eq (2 ^ k) (Nat.two_pow_pos k)] at h3nat
  exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) h3nat

private lemma putnam_2018_b3_conditions_of_chain {m k n : ℕ}
    (hk : k = 2 ^ m) (hn : n = 2 ^ k) (hm_dvd : m ∣ 2 ^ m) :
    ((n : ℤ) ∣ (2 ^ n : ℤ) ∧
      (n - 1 : ℤ) ∣ (2 ^ n - 1 : ℤ) ∧
      (n - 2 : ℤ) ∣ (2 ^ n - 2 : ℤ)) := by
  have hk_dvd : k ∣ 2 ^ k := by
    rw [hk]
    exact pow_dvd_pow 2 (Nat.le_of_lt (Nat.lt_pow_self (n := m) (a := 2) (by norm_num)))
  have h1nat : n ∣ 2 ^ n := by
    rw [hn]
    exact pow_dvd_pow 2 (Nat.le_of_lt (Nat.lt_pow_self (n := k) (a := 2) (by norm_num)))
  have h2nat : n - 1 ∣ 2 ^ n - 1 := by
    rw [hn]
    exact Nat.pow_sub_one_dvd_pow_sub_one 2 hk_dvd
  have hkpos : 0 < k := by rw [hk]; exact Nat.two_pow_pos m
  have hkm1_dvd : k - 1 ∣ 2 ^ k - 1 := by
    rw [hk]
    exact Nat.pow_sub_one_dvd_pow_sub_one 2 hm_dvd
  have hcore : 2 ^ (k - 1) - 1 ∣ 2 ^ (2 ^ k - 1) - 1 := by
    exact (putnam_2018_b3_two_pow_sub_one_dvd_iff (k - 1) (2 ^ k - 1)).mpr hkm1_dvd
  have h3nat : n - 2 ∣ 2 ^ n - 2 := by
    rw [hn]
    rw [putnam_2018_b3_two_pow_sub_two_eq k hkpos,
      putnam_2018_b3_two_pow_sub_two_eq (2 ^ k) (Nat.two_pow_pos k)]
    exact mul_dvd_mul_left 2 hcore
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast h1nat
  · have hn1 : 1 ≤ n := by rw [hn]; exact Nat.one_le_two_pow
    have h2n1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    exact_mod_cast h2nat
  · have hnpos : 0 < n := by rw [hn]; exact Nat.two_pow_pos k
    have hn2 : 2 ≤ n := by
      rw [hn]
      exact Nat.succ_le_of_lt (Nat.one_lt_two_pow (ne_of_gt hkpos))
    have h2n2 : 2 ≤ 2 ^ n := Nat.succ_le_of_lt (Nat.one_lt_two_pow (ne_of_gt hnpos))
    exact_mod_cast h3nat

private def putnam_2018_b3_candidate (r : ℕ) : ℕ := 2 ^ (2 ^ (2 ^ r))

private lemma putnam_2018_b3_candidate_conditions (r : ℕ) :
    ((putnam_2018_b3_candidate r : ℤ) ∣ (2 ^ putnam_2018_b3_candidate r : ℤ) ∧
      (putnam_2018_b3_candidate r - 1 : ℤ) ∣
        (2 ^ putnam_2018_b3_candidate r - 1 : ℤ) ∧
      (putnam_2018_b3_candidate r - 2 : ℤ) ∣
        (2 ^ putnam_2018_b3_candidate r - 2 : ℤ)) := by
  dsimp [putnam_2018_b3_candidate]
  apply putnam_2018_b3_conditions_of_chain (m := 2 ^ r) (k := 2 ^ (2 ^ r))
    (n := 2 ^ (2 ^ (2 ^ r)))
  · rfl
  · rfl
  · exact pow_dvd_pow 2 (Nat.le_of_lt (Nat.lt_pow_self (n := r) (a := 2) (by norm_num)))

set_option exponentiation.threshold 500 in
private lemma putnam_2018_b3_large_bound : 10 ^ 100 < 2 ^ (2 ^ 16) := by
  calc
    10 ^ 100 < 16 ^ 100 := Nat.pow_lt_pow_left (by norm_num : 10 < 16)
      (by norm_num : 100 ≠ 0)
    _ = (2 ^ 4) ^ 100 := by norm_num
    _ = 2 ^ (4 * 100) := by rw [pow_mul]
    _ ≤ 2 ^ (2 ^ 16) := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2)
      (by norm_num : 4 * 100 ≤ 2 ^ 16)

abbrev putnam_2018_b3_solution : Set ℕ := ({2 ^ 2, 2 ^ 4, 2 ^ 16, 2 ^ 256} : Set ℕ)

private lemma putnam_2018_b3_mem_solution_iff (n : ℕ) :
    n ∈ putnam_2018_b3_solution ↔ ∃ r, r < 4 ∧ n = putnam_2018_b3_candidate r := by
  constructor
  · intro hn
    rw [putnam_2018_b3_solution] at hn
    rcases hn with h | h | h | h
    · exact ⟨0, by norm_num, by simpa [putnam_2018_b3_candidate] using h⟩
    · exact ⟨1, by norm_num, by simpa [putnam_2018_b3_candidate] using h⟩
    · exact ⟨2, by norm_num, by simpa [putnam_2018_b3_candidate] using h⟩
    · exact ⟨3, by norm_num, by simpa [putnam_2018_b3_candidate] using h⟩
  · rintro ⟨r, hr, rfl⟩
    interval_cases r <;> simp [putnam_2018_b3_solution, putnam_2018_b3_candidate]

-- {2^2, 2^4, 2^16, 2^256}
/--
Find all positive integers $n < 10^{100}$ for which simultaneously $n$ divides $2^n$, $n-1$ divides $2^n-1$, and $n-2$ divides $2^n - 2$.
-/
theorem putnam_2018_b3
  (n : ℕ) (hn : 0 < n) :
  (n < 10^100 ∧ ((n : ℤ) ∣ (2^n : ℤ) ∧ (n - 1 : ℤ) ∣ (2^n - 1 : ℤ) ∧ (n - 2 : ℤ) ∣ (2^n - 2 : ℤ))) ↔ n ∈ putnam_2018_b3_solution :=
by
  constructor
  · rintro ⟨hn_bound, h1, h2, h3⟩
    have h1nat : n ∣ 2 ^ n := by exact_mod_cast h1
    rcases (putnam_2018_b3_dvd_two_pow_self_iff_exists.mp h1nat) with ⟨k, hn_eq⟩
    subst n
    have h2nat : 2 ^ k - 1 ∣ 2 ^ (2 ^ k) - 1 := by
      have hle1 : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
      have hle2 : (1 : ℕ) ≤ 2 ^ (2 ^ k) := Nat.one_le_two_pow
      rw [← Int.natCast_dvd_natCast]
      rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
      exact h2
    have hk_dvd : k ∣ 2 ^ k := (putnam_2018_b3_two_pow_sub_one_dvd_iff k (2 ^ k)).mp h2nat
    rcases (putnam_2018_b3_dvd_two_pow_self_iff_exists.mp hk_dvd) with ⟨m, hk_eq⟩
    have hkpos : 0 < k := by rw [hk_eq]; exact Nat.two_pow_pos m
    have h3red : 2 ^ (k - 1) - 1 ∣ 2 ^ (2 ^ k - 1) - 1 := by
      exact putnam_2018_b3_third_reduces hkpos h3
    have hkm1_dvd : k - 1 ∣ 2 ^ k - 1 :=
      (putnam_2018_b3_two_pow_sub_one_dvd_iff (k - 1) (2 ^ k - 1)).mp h3red
    have hm_dvd : m ∣ 2 ^ m := by
      have htmp : 2 ^ m - 1 ∣ 2 ^ (2 ^ m) - 1 := by
        simpa [hk_eq] using hkm1_dvd
      exact (putnam_2018_b3_two_pow_sub_one_dvd_iff m (2 ^ m)).mp htmp
    rcases (putnam_2018_b3_dvd_two_pow_self_iff_exists.mp hm_dvd) with ⟨r, hm_eq⟩
    have hn_eq_r : 2 ^ k = 2 ^ (2 ^ (2 ^ r)) := by
      rw [hk_eq, hm_eq]
    have hrlt : r < 4 := by
      by_contra hnot
      have hrge : 4 ≤ r := Nat.le_of_not_gt hnot
      have hmge : 16 ≤ 2 ^ r := by
        calc
          16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hrge
      have hkge : 2 ^ 16 ≤ 2 ^ (2 ^ r) := by
        exact Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hmge
      have hnge : 2 ^ (2 ^ 16) ≤ 2 ^ k := by
        rw [hn_eq_r]
        exact Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hkge
      have : 10 ^ 100 < 2 ^ k := lt_of_lt_of_le putnam_2018_b3_large_bound hnge
      omega
    exact (putnam_2018_b3_mem_solution_iff (2 ^ k)).mpr
      ⟨r, hrlt, by simpa [putnam_2018_b3_candidate] using hn_eq_r⟩
  · intro hnmem
    rcases (putnam_2018_b3_mem_solution_iff n).mp hnmem with ⟨r, hr, rfl⟩
    constructor
    · interval_cases r <;> norm_num [putnam_2018_b3_candidate]
    · exact putnam_2018_b3_candidate_conditions r
