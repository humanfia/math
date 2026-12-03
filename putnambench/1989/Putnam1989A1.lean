import Mathlib

private def repunit (b n : ℕ) : ℕ := ∑ i ∈ Finset.range n, b ^ i

private lemma ofDigits_replicate_one (b n : ℕ) :
    Nat.ofDigits b (List.replicate n 1) = repunit b n := by
  induction n with
  | zero => simp [repunit]
  | succ n ih =>
      rw [List.replicate_succ, Nat.ofDigits_cons, ih]
      simp [repunit, Finset.sum_range_succ', Finset.mul_sum, pow_succ, mul_comm]
      ac_rfl

private lemma ofDigits_alt_eq_replicate :
    ∀ l : List ℕ, Odd l.length →
      (∀ i : Fin l.length, l.get i = if Even (i : ℕ) then 1 else 0) →
      Nat.ofDigits 10 l = Nat.ofDigits 100 (List.replicate ((l.length + 1) / 2) 1)
  | [], hodd, _ => by
      rcases hodd with ⟨k, hk⟩
      simp at hk
  | [a], _hodd, hget => by
      have ha : a = 1 := by
        simpa using hget ⟨0, by simp⟩
      simp [ha, Nat.ofDigits]
  | a :: b :: t, hodd, hget => by
      have ha : a = 1 := by
        simpa using hget ⟨0, by simp⟩
      have hb : b = 0 := by
        simpa using hget ⟨1, by simp⟩
      have htodd : Odd t.length := by
        rcases hodd with ⟨k, hk⟩
        use k - 1
        simp at hk
        omega
      have htget : ∀ i : Fin t.length, t.get i = if Even (i : ℕ) then 1 else 0 := by
        intro i
        let j : Fin (List.length (a :: b :: t)) := ⟨i.1 + 2, by simp⟩
        have hj := hget j
        have hgetj : (a :: b :: t).get j = t.get i := by
          simp [j]
        rw [hgetj] at hj
        have heven : (Even (j : ℕ) ↔ Even (i : ℕ)) := by
          simp [j, Nat.even_add]
        by_cases hi : Even (i : ℕ)
        · have hji : Even (j : ℕ) := heven.mpr hi
          simpa [hji, hi] using hj
        · have hji : ¬ Even (j : ℕ) := fun h => hi (heven.mp h)
          simpa [hji, hi] using hj
      have ih := ofDigits_alt_eq_replicate t htodd htget
      have hdiv : ((List.length (a :: b :: t) + 1) / 2) = ((t.length + 1) / 2) + 1 := by
        rcases htodd with ⟨k, hk⟩
        simp [List.length, hk]
        omega
      simp only [Nat.ofDigits_cons]
      rw [ih, hdiv, List.replicate_succ, Nat.ofDigits_cons, ha, hb]
      ring

private lemma repunit_mul_pred (b n : ℕ) (hb : 1 ≤ b) :
    repunit b n * (b - 1) = b ^ n - 1 := by
  simpa [repunit] using geom_sum_mul_of_one_le (x := b) hb n

private lemma hundred_pow_eq_ten_pow_sq (r : ℕ) : 100 ^ r = (10 ^ r) ^ 2 := by
  rw [show (100 : ℕ) = 10 ^ 2 by norm_num]
  rw [← pow_mul]
  rw [mul_comm]
  rw [pow_mul]

private lemma repunit100_even_factor (s : ℕ) :
    repunit 100 (2 * s) = repunit 100 s * (100 ^ s + 1) := by
  apply Nat.mul_right_cancel (by norm_num : 0 < 99)
  calc
    repunit 100 (2 * s) * 99 = 100 ^ (2 * s) - 1 := by
      simpa using repunit_mul_pred 100 (2 * s) (by norm_num)
    _ = (100 ^ s - 1) * (100 ^ s + 1) := by
      have hp : 100 ^ (2 * s) = (100 ^ s) ^ 2 := by
        rw [show 2 * s = s * 2 by ring, pow_mul]
      rw [hp]
      change (100 ^ s) ^ 2 - (1 : ℕ) ^ 2 = (100 ^ s - 1) * (100 ^ s + 1)
      rw [Nat.sq_sub_sq]
      rw [mul_comm]
    _ = (repunit 100 s * 99) * (100 ^ s + 1) := by
      rw [repunit_mul_pred 100 s (by norm_num)]
    _ = (repunit 100 s * (100 ^ s + 1)) * 99 := by ring

private lemma repunit100_odd_factor {r : ℕ} (hr : Odd r) :
    repunit 100 r = repunit 10 r * ((10 ^ r + 1) / 11) := by
  apply Nat.mul_right_cancel (by norm_num : 0 < 99)
  have h11 : 11 ∣ 10 ^ r + 1 := by
    simpa using Odd.nat_add_dvd_pow_add_pow 10 1 hr
  have hB : ((10 ^ r + 1) / 11) * 11 = 10 ^ r + 1 := Nat.div_mul_cancel h11
  calc
    repunit 100 r * 99 = 100 ^ r - 1 := by
      simpa using repunit_mul_pred 100 r (by norm_num)
    _ = (10 ^ r - 1) * (10 ^ r + 1) := by
      rw [hundred_pow_eq_ten_pow_sq]
      change (10 ^ r) ^ 2 - (1 : ℕ) ^ 2 = (10 ^ r - 1) * (10 ^ r + 1)
      rw [Nat.sq_sub_sq]
      rw [mul_comm]
    _ = (repunit 10 r * 9) * (((10 ^ r + 1) / 11) * 11) := by
      rw [repunit_mul_pred 10 r (by norm_num), hB]
    _ = (repunit 10 r * ((10 ^ r + 1) / 11)) * 99 := by ring

private lemma repunit_ne_one_of_two_le (b n : ℕ) (hb : 2 ≤ b) (hn : 2 ≤ n) :
    repunit b n ≠ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  change (∑ i ∈ Finset.range (2 + m), b ^ i) ≠ 1
  rw [show 2 + m = m + 2 by omega]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp
  omega

private lemma repunit100_not_prime_of_ne_two {r : ℕ} (hr2 : r ≠ 2) :
    ¬ Nat.Prime (repunit 100 r) := by
  have hcases : r = 0 ∨ r = 1 ∨ 3 ≤ r := by omega
  rcases hcases with rfl | rfl | hr3
  · norm_num [repunit]
  · norm_num [repunit]
  · by_cases heven : Even r
    · rcases heven with ⟨s, rfl⟩
      have hs2 : 2 ≤ s := by omega
      have hfactor : repunit 100 (s + s) = repunit 100 s * (100 ^ s + 1) := by
        simpa [two_mul] using repunit100_even_factor s
      refine Nat.not_prime_of_mul_eq hfactor.symm ?_ ?_
      · exact repunit_ne_one_of_two_le 100 s (by norm_num) hs2
      · intro h
        have hpow_pos : 0 < 100 ^ s := pow_pos (by norm_num) s
        nlinarith
    · have hodd : Odd r := Nat.not_even_iff_odd.mp heven
      refine Nat.not_prime_of_mul_eq (repunit100_odd_factor hodd).symm ?_ ?_
      · exact repunit_ne_one_of_two_le 10 r (by norm_num) (by omega)
      · intro hB1
        have h11 : 11 ∣ 10 ^ r + 1 := by
          simpa using Odd.nat_add_dvd_pow_add_pow 10 1 hodd
        have hB : ((10 ^ r + 1) / 11) * 11 = 10 ^ r + 1 := Nat.div_mul_cancel h11
        have hpow_ge : 10 ^ r ≥ 10 ^ 3 := pow_le_pow_right₀ (by norm_num : 1 ≤ 10) hr3
        nlinarith

private lemma repunit100_prime_eq_two {r : ℕ} (hp : Nat.Prime (repunit 100 r)) : r = 2 := by
  by_contra h
  exact (repunit100_not_prime_of_ne_two h) hp

abbrev putnam_1989_a1_solution : ℕ∞ := 1
-- 1
/--
How many primes among the positive integers, written as usual in base $10$, are alternating $1$'s and $0$'s, beginning and ending with $1$?
-/
theorem putnam_1989_a1
    (pdigalt : List ℕ → Prop)
    (hpdigalt : ∀ l, pdigalt l ↔ Odd l.length ∧ (∀ i, l.get i = if Even (i : ℕ) then 1 else 0)) :
    {p : ℕ | p.Prime ∧ pdigalt (Nat.digits 10 p)}.encard = putnam_1989_a1_solution :=
  by
  have hset : {p : ℕ | p.Prime ∧ pdigalt (Nat.digits 10 p)} = {101} := by
    ext p
    constructor
    · intro hp
      rcases hp with ⟨hpprime, hpalt⟩
      rcases (hpdigalt (Nat.digits 10 p)).mp hpalt with ⟨hodd, hget⟩
      let r := ((Nat.digits 10 p).length + 1) / 2
      have hp_rep : p = repunit 100 r := by
        have h := ofDigits_alt_eq_replicate (Nat.digits 10 p) hodd hget
        rw [ofDigits_replicate_one] at h
        exact (Nat.ofDigits_digits 10 p).symm.trans h
      have hpprime_rep : Nat.Prime (repunit 100 r) := by
        rwa [hp_rep] at hpprime
      have hr : r = 2 := repunit100_prime_eq_two hpprime_rep
      have hp101 : p = 101 := by
        rw [hp_rep, hr]
        norm_num [repunit]
      simp [hp101]
    · intro hp
      have hp101 : p = 101 := by simpa using hp
      subst p
      constructor
      · norm_num
      · apply (hpdigalt (Nat.digits 10 101)).mpr
        native_decide
  rw [putnam_1989_a1_solution, hset, Set.encard_singleton]
