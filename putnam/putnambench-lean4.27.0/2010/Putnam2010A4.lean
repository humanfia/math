import Mathlib

private lemma putnam_2010_a4_add_one_dvd_sq_sub_one (a : ℕ) :
    a + 1 ∣ a ^ 2 - 1 := by
  refine ⟨a - 1, ?_⟩
  simpa [pow_two] using mul_self_tsub_one a

private lemma putnam_2010_a4_period_dvd (r : ℕ) :
    10 ^ (2 ^ r) + 1 ∣ 10 ^ (2 ^ (r + 1)) - 1 := by
  have hpow : 10 ^ (2 ^ (r + 1)) = (10 ^ (2 ^ r)) ^ 2 := by
    rw [pow_succ, pow_mul]
  rw [hpow]
  exact putnam_2010_a4_add_one_dvd_sq_sub_one _

private lemma putnam_2010_a4_two_pow_succ_dvd_ten_pow {r n : ℕ}
    (h : r + 1 ≤ n) :
    2 ^ (r + 1) ∣ 10 ^ n := by
  have htwo : 2 ^ n ∣ 10 ^ n := by
    have h10 : 10 = 2 * 5 := by norm_num
    rw [h10, mul_pow]
    exact dvd_mul_right _ _
  exact (pow_dvd_pow 2 h).trans htwo

private lemma putnam_2010_a4_periodic_dvd {r e : ℕ}
    (he : 2 ^ (r + 1) ∣ e) :
    10 ^ (2 ^ r) + 1 ∣ 10 ^ e - 1 := by
  exact (putnam_2010_a4_period_dvd r).trans
    (Nat.pow_sub_one_dvd_pow_sub_one (x := 10) he)

/--
Prove that for each positive integer $n$, the number $10^{10^{10^n}} + 10^{10^n} + 10^n - 1$ is not prime.
-/
theorem putnam_2010_a4
: ∀ n : ℕ, n > 0 → ¬Nat.Prime (10^10^10^n + 10^10^n + 10^n - 1) :=
by
  intro n hn
  rcases Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hn) with ⟨r, m, hm_odd, hn_eq⟩
  let d := 10 ^ (2 ^ r) + 1
  let X := 10 ^ (10 ^ (10 ^ n))
  let Y := 10 ^ (10 ^ n)
  let Z := 10 ^ n
  change ¬Nat.Prime (X + Y + Z - 1)
  have hm_pos : 0 < m := hm_odd.pos
  have hpow_le_n : 2 ^ r ≤ n := by
    rw [hn_eq]
    exact Nat.le_mul_of_pos_right (2 ^ r) hm_pos
  have hrsucc_le_n : r + 1 ≤ n :=
    (Nat.succ_le_of_lt r.lt_two_pow_self).trans hpow_le_n
  have hdivZexp : 2 ^ (r + 1) ∣ Z := by
    dsimp [Z]
    exact putnam_2010_a4_two_pow_succ_dvd_ten_pow hrsucc_le_n
  have hn_le_Z : n ≤ Z := by
    dsimp [Z]
    exact (Nat.le_of_lt n.lt_two_pow_self).trans
      (Nat.pow_le_pow_left (by norm_num : 2 ≤ 10) n)
  have hZ_dvd_Y : Z ∣ Y := by
    dsimp [Z, Y]
    exact pow_dvd_pow 10 hn_le_Z
  have hdivYexp : 2 ^ (r + 1) ∣ Y := hdivZexp.trans hZ_dvd_Y
  have hdvdX : d ∣ X - 1 := by
    dsimp [d, X, Y]
    exact putnam_2010_a4_periodic_dvd (r := r) hdivYexp
  have hdvdY : d ∣ Y - 1 := by
    dsimp [d, Y, Z]
    exact putnam_2010_a4_periodic_dvd (r := r) hdivZexp
  have hdvdZ : d ∣ Z + 1 := by
    have hraw := Odd.nat_add_dvd_pow_add_pow (x := 10 ^ (2 ^ r)) (y := 1) hm_odd
    have hpow_nm : (10 ^ (2 ^ r)) ^ m = Z := by
      dsimp [Z]
      rw [← pow_mul, hn_eq]
    simpa [d, hpow_nm] using hraw
  have hdvdN : d ∣ X + Y + Z - 1 := by
    have hsum : d ∣ (X - 1) + (Y - 1) + (Z + 1) :=
      dvd_add (dvd_add hdvdX hdvdY) hdvdZ
    have hXpos : 1 ≤ X := by
      dsimp [X]
      exact Nat.one_le_pow (10 ^ (10 ^ n)) 10 (by norm_num)
    have hYpos : 1 ≤ Y := by
      dsimp [Y]
      exact Nat.one_le_pow (10 ^ n) 10 (by norm_num)
    have hdecomp : X + Y + Z - 1 = (X - 1) + (Y - 1) + (Z + 1) := by
      omega
    simpa [hdecomp]
  have hd_two : 2 ≤ d := by
    dsimp [d]
    have hA : 1 ≤ 10 ^ (2 ^ r) := by
      exact Nat.one_le_pow (2 ^ r) 10 (by norm_num)
    omega
  have hd_lt : d < X + Y + Z - 1 := by
    have hA_le_Z : 10 ^ (2 ^ r) ≤ Z := by
      dsimp [Z]
      exact Nat.pow_le_pow_right (by norm_num : 0 < 10) hpow_le_n
    have hd_le_Z1 : d ≤ Z + 1 := by
      dsimp [d]
      omega
    have hExpX : 10 ^ (10 ^ n) ≠ 0 := by
      exact ne_of_gt (Nat.pow_pos (by norm_num : 0 < 10))
    have hX_two : 2 ≤ X := by
      dsimp [X]
      exact one_lt_pow₀ (by norm_num : 1 < (10 : ℕ)) hExpX
    have hY_one : 1 ≤ Y := by
      dsimp [Y]
      exact Nat.one_le_pow (10 ^ n) 10 (by norm_num)
    have hZ1_lt_N : Z + 1 < X + Y + Z - 1 := by
      omega
    exact lt_of_le_of_lt hd_le_Z1 hZ1_lt_N
  exact Nat.not_prime_of_dvd_of_lt hdvdN hd_two hd_lt
