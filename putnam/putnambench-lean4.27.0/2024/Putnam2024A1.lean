import Mathlib

noncomputable abbrev putnam_2024_a1_solution : Set ℕ := {1}

private lemma putnam_2024_a1_two_dvd_of_four_dvd_two_mul {m : ℕ}
    (h : 4 ∣ 2 * m) : 2 ∣ m := by
  rcases h with ⟨k, hk⟩
  use k
  omega

private lemma putnam_2024_a1_two_dvd_of_eight_dvd_four_mul {m : ℕ}
    (h : 8 ∣ 4 * m) : 2 ∣ m := by
  rcases h with ⟨k, hk⟩
  use k
  omega

private lemma putnam_2024_a1_three_dvd_of_nine_dvd_three_mul {m : ℕ}
    (h : 9 ∣ 3 * m) : 3 ∣ m := by
  rcases h with ⟨k, hk⟩
  use k
  omega

private lemma putnam_2024_a1_four_dvd_pow_of_two_dvd {x n : ℕ}
    (hx : 2 ∣ x) (hn : 2 ≤ n) : 4 ∣ x ^ n := by
  have h2pow : 2 ^ n ∣ x ^ n := pow_dvd_pow_of_dvd hx n
  have h4pow : 4 ∣ 2 ^ n := by
    simpa using Nat.pow_dvd_pow 2 hn
  exact dvd_trans h4pow h2pow

private lemma putnam_2024_a1_eight_dvd_pow_of_two_dvd {x n : ℕ}
    (hx : 2 ∣ x) (hn : 3 ≤ n) : 8 ∣ x ^ n := by
  have h2pow : 2 ^ n ∣ x ^ n := pow_dvd_pow_of_dvd hx n
  have h8pow : 8 ∣ 2 ^ n := by
    simpa using Nat.pow_dvd_pow 2 hn
  exact dvd_trans h8pow h2pow

private lemma putnam_2024_a1_two_dvd_b {n a b c : ℕ}
    (h : 2 * a ^ n + 3 * b ^ n = 4 * c ^ n) : 2 ∣ b := by
  have hsum : 2 ∣ 2 * a ^ n + 3 * b ^ n := by
    rw [h]
    exact dvd_mul_of_dvd_left (by norm_num : 2 ∣ 4) (c ^ n)
  have hterm : 2 ∣ 3 * b ^ n :=
    (Nat.dvd_add_right (dvd_mul_right 2 (a ^ n))).mp hsum
  have hbpow : 2 ∣ b ^ n :=
    (by norm_num : Nat.Coprime 2 3).dvd_of_dvd_mul_left hterm
  exact Nat.prime_two.dvd_of_dvd_pow hbpow

private lemma putnam_2024_a1_two_dvd_a {n a b c : ℕ}
    (hn : 2 ≤ n) (h : 2 * a ^ n + 3 * b ^ n = 4 * c ^ n) : 2 ∣ a := by
  have hb : 2 ∣ b := putnam_2024_a1_two_dvd_b h
  have hb4pow : 4 ∣ b ^ n := putnam_2024_a1_four_dvd_pow_of_two_dvd hb hn
  have h3b : 4 ∣ 3 * b ^ n := dvd_mul_of_dvd_right hb4pow 3
  have hsum : 4 ∣ 2 * a ^ n + 3 * b ^ n := by
    rw [h]
    exact dvd_mul_right 4 (c ^ n)
  have h2a : 4 ∣ 2 * a ^ n := (Nat.dvd_add_left h3b).mp hsum
  have hapow : 2 ∣ a ^ n := putnam_2024_a1_two_dvd_of_four_dvd_two_mul h2a
  exact Nat.prime_two.dvd_of_dvd_pow hapow

private lemma putnam_2024_a1_two_dvd_c {n a b c : ℕ}
    (hn : 3 ≤ n) (h : 2 * a ^ n + 3 * b ^ n = 4 * c ^ n) : 2 ∣ c := by
  have hn2 : 2 ≤ n := by omega
  have ha : 2 ∣ a := putnam_2024_a1_two_dvd_a hn2 h
  have hb : 2 ∣ b := putnam_2024_a1_two_dvd_b h
  have ha8pow : 8 ∣ a ^ n := putnam_2024_a1_eight_dvd_pow_of_two_dvd ha hn
  have hb8pow : 8 ∣ b ^ n := putnam_2024_a1_eight_dvd_pow_of_two_dvd hb hn
  have h2a : 8 ∣ 2 * a ^ n := dvd_mul_of_dvd_right ha8pow 2
  have h3b : 8 ∣ 3 * b ^ n := dvd_mul_of_dvd_right hb8pow 3
  have hsum : 8 ∣ 2 * a ^ n + 3 * b ^ n := dvd_add h2a h3b
  have hrhs : 8 ∣ 4 * c ^ n := by simpa [h] using hsum
  have hcpow : 2 ∣ c ^ n := putnam_2024_a1_two_dvd_of_eight_dvd_four_mul hrhs
  exact Nat.prime_two.dvd_of_dvd_pow hcpow

private lemma putnam_2024_a1_sq_mod_three_of_mod_eq_zero {a : ℕ}
    (ha : a % 3 = 0) : a ^ 2 % 3 = 0 := by
  have hm : a ≡ 0 [MOD 3] := by simpa [ha] using (Nat.mod_modEq a 3).symm
  have hsq : a ^ 2 ≡ 0 [MOD 3] := by simpa using hm.pow 2
  have hrem : a ^ 2 % 3 ≡ 0 [MOD 3] := (Nat.mod_modEq (a ^ 2) 3).trans hsq
  exact Nat.ModEq.eq_of_lt_of_lt hrem (Nat.mod_lt _ (by norm_num : 0 < 3)) (by norm_num)

private lemma putnam_2024_a1_sq_mod_three_of_mod_eq_one {a : ℕ}
    (ha : a % 3 = 1) : a ^ 2 % 3 = 1 := by
  have hm : a ≡ 1 [MOD 3] := by simpa [ha] using (Nat.mod_modEq a 3).symm
  have hsq : a ^ 2 ≡ 1 [MOD 3] := by simpa using hm.pow 2
  have hrem : a ^ 2 % 3 ≡ 1 [MOD 3] := (Nat.mod_modEq (a ^ 2) 3).trans hsq
  exact Nat.ModEq.eq_of_lt_of_lt hrem (Nat.mod_lt _ (by norm_num : 0 < 3)) (by norm_num)

private lemma putnam_2024_a1_sq_mod_three_of_mod_eq_two {a : ℕ}
    (ha : a % 3 = 2) : a ^ 2 % 3 = 1 := by
  have hm : a ≡ 2 [MOD 3] := by simpa [ha] using (Nat.mod_modEq a 3).symm
  have hsq : a ^ 2 ≡ 2 ^ 2 [MOD 3] := hm.pow 2
  have hsq' : a ^ 2 ≡ 1 [MOD 3] := hsq.trans (by decide : 2 ^ 2 ≡ 1 [MOD 3])
  have hrem : a ^ 2 % 3 ≡ 1 [MOD 3] := (Nat.mod_modEq (a ^ 2) 3).trans hsq'
  exact Nat.ModEq.eq_of_lt_of_lt hrem (Nat.mod_lt _ (by norm_num : 0 < 3)) (by norm_num)

private lemma putnam_2024_a1_sq_mod_three_eq_zero_or_one (a : ℕ) :
    a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1 := by
  have ha_lt := Nat.mod_lt a (by norm_num : 0 < 3)
  interval_cases h : a % 3
  · left
    exact putnam_2024_a1_sq_mod_three_of_mod_eq_zero h
  · right
    exact putnam_2024_a1_sq_mod_three_of_mod_eq_one h
  · right
    exact putnam_2024_a1_sq_mod_three_of_mod_eq_two h

private lemma putnam_2024_a1_three_dvd_a_c {a b c : ℕ}
    (h : 2 * a ^ 2 + 3 * b ^ 2 = 4 * c ^ 2) : 3 ∣ a ∧ 3 ∣ c := by
  have hmod : (2 * a ^ 2) % 3 = c ^ 2 % 3 := by
    have hraw := congrArg (fun x : ℕ => x % 3) h
    omega
  rcases putnam_2024_a1_sq_mod_three_eq_zero_or_one a with ha0 | ha1
  · rcases putnam_2024_a1_sq_mod_three_eq_zero_or_one c with hc0 | hc1
    · exact ⟨Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero ha0),
        Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hc0)⟩
    · omega
  · rcases putnam_2024_a1_sq_mod_three_eq_zero_or_one c with hc0 | hc1 <;> omega

private lemma putnam_2024_a1_three_dvd_b {a b c : ℕ}
    (h : 2 * a ^ 2 + 3 * b ^ 2 = 4 * c ^ 2) : 3 ∣ b := by
  have hac := putnam_2024_a1_three_dvd_a_c h
  have ha9pow : 9 ∣ a ^ 2 := by
    have h3pow : 3 ^ 2 ∣ a ^ 2 := pow_dvd_pow_of_dvd hac.1 2
    simpa using h3pow
  have hc9pow : 9 ∣ c ^ 2 := by
    have h3pow : 3 ^ 2 ∣ c ^ 2 := pow_dvd_pow_of_dvd hac.2 2
    simpa using h3pow
  have h2a : 9 ∣ 2 * a ^ 2 := dvd_mul_of_dvd_right ha9pow 2
  have hsum : 9 ∣ 2 * a ^ 2 + 3 * b ^ 2 := by
    rw [h]
    exact dvd_mul_of_dvd_right hc9pow 4
  have h3b : 9 ∣ 3 * b ^ 2 := (Nat.dvd_add_right h2a).mp hsum
  have hbpow : 3 ∣ b ^ 2 := putnam_2024_a1_three_dvd_of_nine_dvd_three_mul h3b
  exact Nat.prime_three.dvd_of_dvd_pow hbpow

private lemma putnam_2024_a1_halve_eq {a b c n : ℕ}
    (h : 2 * (2 * a) ^ n + 3 * (2 * b) ^ n = 4 * (2 * c) ^ n) :
    2 * a ^ n + 3 * b ^ n = 4 * c ^ n := by
  have h' : 2 ^ n * (2 * a ^ n + 3 * b ^ n) = 2 ^ n * (4 * c ^ n) := by
    calc
      2 ^ n * (2 * a ^ n + 3 * b ^ n) = 2 * (2 * a) ^ n + 3 * (2 * b) ^ n := by
        ring_nf
      _ = 4 * (2 * c) ^ n := h
      _ = 2 ^ n * (4 * c ^ n) := by
        ring_nf
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ n) h'

private lemma putnam_2024_a1_third_eq {a b c : ℕ}
    (h : 2 * (3 * a) ^ 2 + 3 * (3 * b) ^ 2 = 4 * (3 * c) ^ 2) :
    2 * a ^ 2 + 3 * b ^ 2 = 4 * c ^ 2 := by
  have h' : 9 * (2 * a ^ 2 + 3 * b ^ 2) = 9 * (4 * c ^ 2) := by
    calc
      9 * (2 * a ^ 2 + 3 * b ^ 2) = 2 * (3 * a) ^ 2 + 3 * (3 * b) ^ 2 := by
        ring_nf
      _ = 4 * (3 * c) ^ 2 := h
      _ = 9 * (4 * c ^ 2) := by
        ring_nf
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 9) h'

private lemma putnam_2024_a1_no_solution_by_descent {n : ℕ}
    (hdesc : ∀ {a b c : ℕ}, 0 < a → 0 < b → 0 < c →
      2 * a ^ n + 3 * b ^ n = 4 * c ^ n →
      ∃ a' b' c' : ℕ, 0 < a' ∧ 0 < b' ∧ 0 < c' ∧
        2 * a' ^ n + 3 * b' ^ n = 4 * c' ^ n ∧ c' < c) :
    ¬ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      2 * a ^ n + 3 * b ^ n = 4 * c ^ n := by
  classical
  intro hsol
  let P : ℕ → Prop := fun c => 0 < c ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
    2 * a ^ n + 3 * b ^ n = 4 * c ^ n
  have hP : ∃ c, P c := by
    rcases hsol with ⟨a, b, c, ha, hb, hc, h⟩
    exact ⟨c, hc, a, b, ha, hb, h⟩
  let c0 := Nat.find hP
  have hc0spec : P c0 := Nat.find_spec hP
  rcases hc0spec with ⟨hc0pos, a, b, hapos, hbpos, heq⟩
  rcases hdesc hapos hbpos hc0pos heq with ⟨a', b', c', ha', hb', hc', heq', hlt⟩
  have hc'P : P c' := ⟨hc', a', b', ha', hb', heq'⟩
  exact (Nat.find_min hP hlt) hc'P

private lemma putnam_2024_a1_no_solution_two :
    ¬ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      2 * a ^ 2 + 3 * b ^ 2 = 4 * c ^ 2 := by
  refine putnam_2024_a1_no_solution_by_descent ?_
  intro a b c ha hb hc h
  have hac := putnam_2024_a1_three_dvd_a_c h
  have hb3 := putnam_2024_a1_three_dvd_b h
  rcases hac.1 with ⟨a1, rfl⟩
  rcases hb3 with ⟨b1, rfl⟩
  rcases hac.2 with ⟨c1, rfl⟩
  have ha1 : 0 < a1 := by omega
  have hb1 : 0 < b1 := by omega
  have hc1 : 0 < c1 := by omega
  refine ⟨a1, b1, c1, ha1, hb1, hc1, putnam_2024_a1_third_eq h, ?_⟩
  omega

private lemma putnam_2024_a1_no_solution_ge_three {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      2 * a ^ n + 3 * b ^ n = 4 * c ^ n := by
  refine putnam_2024_a1_no_solution_by_descent ?_
  intro a b c ha hb hc h
  have hn2 : 2 ≤ n := by omega
  have ha2 := putnam_2024_a1_two_dvd_a hn2 h
  have hb2 := putnam_2024_a1_two_dvd_b h
  have hc2 := putnam_2024_a1_two_dvd_c hn h
  rcases ha2 with ⟨a1, rfl⟩
  rcases hb2 with ⟨b1, rfl⟩
  rcases hc2 with ⟨c1, rfl⟩
  have ha1 : 0 < a1 := by omega
  have hb1 : 0 < b1 := by omega
  have hc1 : 0 < c1 := by omega
  refine ⟨a1, b1, c1, ha1, hb1, hc1, putnam_2024_a1_halve_eq h, ?_⟩
  omega

/--
Determine all positive integers $n$ for which there exist positive integers $a$, $b$ and $c$ satisfying $2a^n + 3b^n = 4c^n$.
-/
theorem putnam_2024_a1 :
    {n : ℕ | 0 < n ∧ ∃ (a b c : ℕ), 0 < a ∧ 0 < b ∧ 0 < c ∧ 2*a^n + 3*b^n = 4*c^n}
      = putnam_2024_a1_solution := by
  ext n
  constructor
  · intro hn
    rcases hn with ⟨hnpos, a, b, c, ha, hb, hc, h⟩
    by_cases hn1 : n = 1
    · simp [putnam_2024_a1_solution, hn1]
    · have hn2 : 2 ≤ n := by omega
      by_cases hn_eq_two : n = 2
      · subst n
        exact False.elim (putnam_2024_a1_no_solution_two ⟨a, b, c, ha, hb, hc, by simpa using h⟩)
      · have hn3 : 3 ≤ n := by omega
        exact False.elim (putnam_2024_a1_no_solution_ge_three hn3 ⟨a, b, c, ha, hb, hc, h⟩)
  · intro hn
    have hn1 : n = 1 := by
      simpa [putnam_2024_a1_solution] using hn
    subst n
    refine ⟨by norm_num, 1, 2, 2, by norm_num, by norm_num, by norm_num, ?_⟩
    norm_num
