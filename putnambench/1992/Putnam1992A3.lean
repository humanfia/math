import Mathlib

open Topology Filter Nat

lemma putnam_1992_a3_sq_sum_gt_mul {x y : ℕ} (hx : 0 < x) :
    x * y < x ^ 2 + y ^ 2 := by
  have hxy_int : (x : ℤ) * (y : ℤ) < (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by
    nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ)), hx]
  exact_mod_cast hxy_int

lemma putnam_1992_a3_eq_of_mul_dvd_sq_add_sq {x y : ℕ} (hx : 0 < x)
    (hdiv : x * y ∣ x ^ 2 + y ^ 2) : x = y := by
  let d := x.gcd y
  let a := x / d
  let b := y / d
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left y hx
  have hx_eq : x = d * a := by
    dsimp [a, d]
    rw [mul_comm]
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_left x y)).symm
  have hy_eq : y = d * b := by
    dsimp [b, d]
    rw [mul_comm]
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_right x y)).symm
  have habcop : a.Coprime b := by
    simpa [a, b, d] using Nat.coprime_div_gcd_div_gcd (m := x) (n := y) hdpos
  rcases hdiv with ⟨q, hq⟩
  have hd2pos : 0 < d * d := mul_pos hdpos hdpos
  have hcancel : a ^ 2 + b ^ 2 = a * b * q := by
    apply Nat.eq_of_mul_eq_mul_left hd2pos
    calc
      d * d * (a ^ 2 + b ^ 2) = x ^ 2 + y ^ 2 := by
        rw [hx_eq, hy_eq]
        ring
      _ = x * y * q := hq
      _ = d * d * (a * b * q) := by
        rw [hx_eq, hy_eq]
        ring
  have habdiv : a * b ∣ a ^ 2 + b ^ 2 := ⟨q, hcancel⟩
  have hadivsum : a ∣ a ^ 2 + b ^ 2 := dvd_trans (dvd_mul_right a b) habdiv
  have hadiva2 : a ∣ a ^ 2 := by simp [pow_two]
  have hadivb2 : a ∣ b ^ 2 := by
    have := Nat.dvd_sub hadivsum hadiva2
    simpa [Nat.add_sub_cancel_left] using this
  have hadivb : a ∣ b := habcop.dvd_of_dvd_mul_left (by simpa [pow_two] using hadivb2)
  have hadiv1 : a ∣ 1 := habcop.dvd_of_dvd_mul_left (by simpa using hadivb)
  have ha1 : a = 1 := Nat.eq_one_of_dvd_one hadiv1
  have hbdivsum : b ∣ a ^ 2 + b ^ 2 := dvd_trans (dvd_mul_left b a) habdiv
  have hbdivb2 : b ∣ b ^ 2 := by simp [pow_two]
  have hbdiva2 : b ∣ a ^ 2 := by
    have := Nat.dvd_sub hbdivsum hbdivb2
    rw [Nat.add_sub_cancel_right] at this
    exact this
  have hbdiva : b ∣ a := habcop.symm.dvd_of_dvd_mul_left (by simpa [pow_two] using hbdiva2)
  have hbdiv1 : b ∣ 1 := habcop.symm.dvd_of_dvd_mul_left (by simpa using hbdiva)
  have hb1 : b = 1 := Nat.eq_one_of_dvd_one hbdiv1
  calc
    x = d * a := hx_eq
    _ = d * b := by rw [ha1, hb1]
    _ = y := hy_eq.symm

lemma putnam_1992_a3_diagonal_power {m n x y : ℕ} (hxy : x = y)
    (h : (x ^ 2 + y ^ 2) ^ m = (x * y) ^ n) :
    (2 * x ^ 2) ^ m = (x ^ 2) ^ n := by
  subst y
  simpa [two_mul, pow_two] using h

lemma putnam_1992_a3_two_power_eq {m n x : ℕ} (hx : 0 < x) (hnm : m < n)
    (hdiag : (2 * x ^ 2) ^ m = (x ^ 2) ^ n) :
    2 ^ m = x ^ (2 * (n - m)) := by
  have hxpowpos : 0 < x ^ (2 * m) := pow_pos hx _
  apply Nat.eq_of_mul_eq_mul_right hxpowpos
  calc
    2 ^ m * x ^ (2 * m) = (2 * x ^ 2) ^ m := by
      rw [mul_pow, pow_mul]
    _ = (x ^ 2) ^ n := hdiag
    _ = x ^ (2 * (n - m)) * x ^ (2 * m) := by
      rw [← Nat.pow_sub_mul_pow (x ^ 2) hnm.le, pow_mul, pow_mul]

lemma putnam_1992_a3_solution_equation {m : ℕ} (hmeven : Even m) :
    ((2 ^ (m / 2)) ^ 2 + (2 ^ (m / 2)) ^ 2) ^ m =
      ((2 ^ (m / 2)) * (2 ^ (m / 2))) ^ (m + 1) := by
  let k := m / 2
  have hk : 2 * k = m := by simpa [k] using Nat.two_mul_div_two_of_even hmeven
  change ((2 ^ k) ^ 2 + (2 ^ k) ^ 2) ^ m = ((2 ^ k) * (2 ^ k)) ^ (m + 1)
  rw [← hk]
  ring_nf
  rw [mul_comm]

lemma putnam_1992_a3_classify {m n x y : ℕ}
    (mpos : 0 < m) (xpos : 0 < x) (ypos : 0 < y)
    (hcop : n.Coprime m)
    (heq : (x ^ 2 + y ^ 2) ^ m = (x * y) ^ n) :
    Even m ∧ n = m + 1 ∧ x = 2 ^ (m / 2) ∧ y = 2 ^ (m / 2) := by
  have hAgtB : x * y < x ^ 2 + y ^ 2 := putnam_1992_a3_sq_sum_gt_mul xpos
  rcases Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow hcop.symm heq with ⟨c, hA, hB⟩
  have hpowlt : c ^ m < c ^ n := by
    simpa [hA, hB] using hAgtB
  have hxypos : 0 < x * y := mul_pos xpos ypos
  have hcne0 : c ≠ 0 := by
    intro hc
    have hzero : x * y = 0 := by simpa [hc, mpos.ne'] using hB
    exact hxypos.ne' hzero
  have hcne1 : c ≠ 1 := by
    intro hc
    exact (Nat.ne_of_lt hpowlt) (by simp [hc])
  have hcgt1 : 1 < c := by omega
  have hnm : m < n := (Nat.pow_lt_pow_iff_right hcgt1).mp hpowlt
  have hxydiv : x * y ∣ x ^ 2 + y ^ 2 := by
    have : c ^ m ∣ c ^ n := pow_dvd_pow c hnm.le
    simpa [hA, hB] using this
  have hxy : x = y := putnam_1992_a3_eq_of_mul_dvd_sq_add_sq xpos hxydiv
  have hdiag : (2 * x ^ 2) ^ m = (x ^ 2) ^ n := putnam_1992_a3_diagonal_power hxy heq
  have htwo : 2 ^ m = x ^ (2 * (n - m)) := putnam_1992_a3_two_power_eq xpos hnm hdiag
  have htwod_ne : 2 * (n - m) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Nat.ne_of_gt (Nat.sub_pos_of_lt hnm))
  rcases Nat.exists_base_eq_prime_pow_of_prime_pow_eq_base_pow Nat.prime_two htwod_ne htwo with
    ⟨r, hxpow⟩
  have hx_factor : x.factorization 2 = r := by
    rw [hxpow, Nat.factorization_pow_self Nat.prime_two]
  have hm_eq : m = (2 * (n - m)) * r := by
    simpa [hx_factor] using
      (Nat.exponent_eq_exponent_mul_factorization_of_prime_pow_eq_base_pow Nat.prime_two htwo)
  have hdm : n - m ∣ m := by
    refine ⟨2 * r, ?_⟩
    calc
      m = 2 * (n - m) * r := hm_eq
      _ = (n - m) * (2 * r) := by ring
  have hdn : n - m ∣ n := by
    rcases hdm with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    calc
      n = m + (n - m) := by omega
      _ = (n - m) * k + (n - m) := by
        nth_rewrite 1 [hk]
        rfl
      _ = (n - m) * (k + 1) := by ring
  have hdgcd : n - m ∣ n.gcd m := Nat.dvd_gcd hdn hdm
  have hdone : n - m ∣ 1 := by
    simpa [hcop.gcd_eq_one] using hdgcd
  have hd_eq_one : n - m = 1 := Nat.eq_one_of_dvd_one hdone
  have hn_eq : n = m + 1 := by omega
  have hm_two : m = 2 * r := by
    rw [hd_eq_one] at hm_eq
    omega
  have hmeven : Even m := by
    use r
    omega
  have hr_eq : r = m / 2 := by
    rw [hm_two]
    simp
  have hxsol : x = 2 ^ (m / 2) := by
    rw [hxpow, hr_eq]
  have hysol : y = 2 ^ (m / 2) := by
    rw [← hxy, hxsol]
  exact ⟨hmeven, hn_eq, hxsol, hysol⟩

abbrev putnam_1992_a3_solution : ℕ → Set (ℕ × ℕ × ℕ) :=
  fun m ↦ if Odd m then ∅ else {(m + 1, 2 ^ (m / 2), 2 ^ (m / 2))}

/--
For a given positive integer $m$, find all triples $(n, x, y)$ of positive integers, with $n$ relatively prime to $m$, which satisfy
\[
(x^2 + y^2)^m = (xy)^n.
\]
-/
theorem putnam_1992_a3
(m : ℕ)
(mpos : m > 0)
(S : Set (ℕ × ℕ × ℕ))
(hS : ∀ n x y : ℕ, (n, x, y) ∈ S ↔ n > 0 ∧ x > 0 ∧ y > 0 ∧ Coprime n m ∧ (x ^ 2 + y ^ 2) ^ m = (x * y) ^ n)
: (S = putnam_1992_a3_solution m) := by
  ext t
  rcases t with ⟨n, x, y⟩
  constructor
  · intro ht
    rcases (hS n x y).mp ht with ⟨_, hxpos, hypos, hcop, heq⟩
    rcases putnam_1992_a3_classify mpos hxpos hypos hcop heq with ⟨hmeven, hn, hx, hy⟩
    have hnotodd : ¬ Odd m := Nat.not_odd_iff_even.mpr hmeven
    simp [putnam_1992_a3_solution, hnotodd, hn, hx, hy]
  · intro ht
    by_cases hodd : Odd m
    · simp [putnam_1992_a3_solution, hodd] at ht
    · have ht' : (n, x, y) = (m + 1, 2 ^ (m / 2), 2 ^ (m / 2)) := by
        simpa [putnam_1992_a3_solution, hodd] using ht
      rcases ht'
      have hmeven : Even m := Nat.not_odd_iff_even.mp hodd
      rw [hS]
      refine ⟨Nat.succ_pos m, pow_pos (by norm_num) _, pow_pos (by norm_num) _, ?_, ?_⟩
      · exact (Nat.coprime_self_add_left (m := m) (n := 1)).2 (Nat.coprime_one_left m)
      · exact putnam_1992_a3_solution_equation hmeven
