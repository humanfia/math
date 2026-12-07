import Mathlib

open Topology MvPolynomial Filter Set Metric

private lemma putnam_2009_b6_square (k : ℕ) :
    ((2 : ℤ) ^ k + 1) ^ 2 = (2 : ℤ) ^ (2 * k) + (2 : ℤ) ^ (k + 1) + 1 := by
  rw [show (2 : ℕ) * k = k + k by omega]
  rw [pow_add]
  rw [pow_succ]
  ring

private lemma putnam_2009_b6_square_modeq (r : ℤ) :
    (r - 1) ^ 2 ≡ 1 - 2 * r [ZMOD r ^ 2] := by
  rw [Int.modEq_iff_dvd]
  use -1
  ring

private lemma putnam_2009_b6_step_modeq (r : ℤ) (t : ℕ) :
    (((2 : ℤ) * t + 1) * r - 1) * (1 - 2 * r) ≡
      (((2 : ℤ) * (t + 1) + 1) * r - 1) [ZMOD r ^ 2] := by
  rw [Int.modEq_iff_dvd]
  use 2 * ((2 : ℤ) * t + 1)
  ring

private lemma putnam_2009_b6_pow_modeq (r : ℤ) (t : ℕ) :
    (r - 1) ^ (2 * t + 1) ≡ (((2 : ℤ) * t + 1) * r - 1) [ZMOD r ^ 2] := by
  induction t with
  | zero =>
      norm_num
  | succ t ih =>
      have hsq := putnam_2009_b6_square_modeq r
      have hmul := ih.mul hsq
      have hstep := putnam_2009_b6_step_modeq r t
      have htrans := hmul.trans hstep
      rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega]
      simpa [pow_add, pow_two, sq] using htrans

private lemma putnam_2009_b6_pow_emod_sq_eq (r : ℤ) (t : ℕ) (hrpos : 0 < r)
    (hm_lt : ((2 : ℤ) * t + 1) < r) :
    (r - 1) ^ (2 * t + 1) % (r ^ 2) = (((2 : ℤ) * t + 1) * r - 1) := by
  let m : ℤ := (2 : ℤ) * t + 1
  have hmodeq : (r - 1) ^ (2 * t + 1) ≡ m * r - 1 [ZMOD r ^ 2] := by
    simpa [m] using putnam_2009_b6_pow_modeq r t
  have hmpos : 0 < m := by
    dsimp [m]
    omega
  have hrem_nonneg : 0 ≤ m * r - 1 := by
    have hmulpos : 0 < m * r := mul_pos hmpos hrpos
    omega
  have hrem_lt : m * r - 1 < r ^ 2 := by
    have hmul : m * r < r * r := mul_lt_mul_of_pos_right (by simpa [m] using hm_lt) hrpos
    nlinarith [hmul]
  have h := Int.ModEq.eq hmodeq
  rw [Int.emod_eq_of_lt hrem_nonneg hrem_lt] at h
  exact h

private lemma putnam_2009_b6_linear_emod_pred_eq (r m : ℤ)
    (hmpos : 0 < m) (hm_lt : m < r) :
    (m * r - 1) % (r - 1) = m - 1 := by
  have hmodeq : m * r - 1 ≡ m - 1 [ZMOD r - 1] := by
    rw [Int.modEq_iff_dvd]
    use -m
    ring
  have hnonneg : 0 ≤ m - 1 := by omega
  have hlt : m - 1 < r - 1 := by omega
  have h := Int.ModEq.eq hmodeq
  rw [Int.emod_eq_of_lt hnonneg hlt] at h
  exact h

private lemma putnam_2009_b6_linear_remainder_pos (r m : ℤ)
    (hmpos : 0 < m) (hm_lt : m < r) :
    0 < m * r - 1 := by
  have hmge : 1 ≤ m := by omega
  have hrge : 2 ≤ r := by omega
  have hprod : (1 : ℤ) * 2 ≤ m * r := mul_le_mul hmge hrge (by norm_num) (by omega)
  omega

private lemma putnam_2009_b6_lt_sq_of_lt (x r : ℤ) (hrpos : 0 < r) (hxlt : x < r) :
    x < r ^ 2 := by
  have hrnonneg : 0 ≤ r := le_of_lt hrpos
  have hrmnonneg : 0 ≤ r - 1 := by omega
  have hmul : 0 ≤ r * (r - 1) := mul_nonneg hrnonneg hrmnonneg
  have hsqge : r ≤ r ^ 2 := by nlinarith
  omega

/--
Prove that for every positive integer $n$, there is a sequence of integers $a_0, a_1, \dots, a_{2009}$ with $a_0 = 0$ and $a_{2009} = n$ such that each term after $a_0$ is either an earlier term plus $2^k$ for some nonnegative integer $k$, or of the form $b\,\mathrm{mod}\,c$ for some earlier positive terms $b$ and $c$. [Here $b\,\mathrm{mod}\,c$ denotes the remainder when $b$ is divided by $c$, so $0 \leq (b\,\mathrm{mod}\,c) < c$.]
-/
theorem putnam_2009_b6
  (n : ℕ) (npos : n > 0) :
  (∃ a : ℕ → ℤ,
    a 0 = 0 ∧ a 2009 = n ∧
    ∀ i : Icc 1 2009,
      ((∃ j k : ℕ, j < i ∧ a i = a j + 2 ^ k) ∨
      ∃ b c : ℕ, b < i ∧ c < i ∧ a b > 0 ∧ a c > 0 ∧ a i = (a b) % (a c))) :=
by
  rcases Nat.even_or_odd n with heven | hodd
  · rcases heven with ⟨t, rfl⟩
    let k : ℕ := t + t
    let r : ℤ := (2 : ℤ) ^ k + 1
    let a : ℕ → ℤ := fun i =>
      if i = 0 then 0
      else if i = 1 then (2 : ℤ) ^ (2 * k)
      else if i = 2 then (2 : ℤ) ^ (2 * k) + (2 : ℤ) ^ (k + 1)
      else if i = 3 then r ^ 2
      else if i = 4 then (r - 1) ^ (2 * t + 1)
      else if i = 5 then ((r - 1) ^ (2 * t + 1)) % (r ^ 2)
      else if i = 6 then r - 1
      else if i = 7 then (((r - 1) ^ (2 * t + 1)) % (r ^ 2)) % (r - 1)
      else ((t + t : ℕ) : ℤ)
    have hrpos : 0 < r := by
      dsimp [r]
      positivity
    have hm_lt : ((2 : ℤ) * t + 1) < r := by
      dsimp [r, k]
      have hlt : (((t + t : ℕ) : ℤ)) < (2 : ℤ) ^ (t + t) := by
        exact_mod_cast (Nat.lt_two_pow_self : (t + t) < 2 ^ (t + t))
      omega
    have hmpos : 0 < ((2 : ℤ) * t + 1) := by omega
    have ha5 : a 5 = ((2 : ℤ) * t + 1) * r - 1 := by
      simpa [a] using putnam_2009_b6_pow_emod_sq_eq r t hrpos hm_lt
    have ha7 : a 7 = ((2 : ℤ) * t + 1) - 1 := by
      have hlin := putnam_2009_b6_linear_emod_pred_eq r ((2 : ℤ) * t + 1) hmpos hm_lt
      calc
        a 7 = (((r - 1) ^ (2 * t + 1)) % (r ^ 2)) % (r - 1) := by simp [a]
        _ = (((2 : ℤ) * t + 1) * r - 1) % (r - 1) := by
          rw [putnam_2009_b6_pow_emod_sq_eq r t hrpos hm_lt]
        _ = ((2 : ℤ) * t + 1) - 1 := hlin
    have htarget_lt_rsq : (((t + t : ℕ) : ℤ)) < r ^ 2 := by
      have htr : (((t + t : ℕ) : ℤ)) < r := by
        have : (((t + t : ℕ) : ℤ)) < ((2 : ℤ) * t + 1) := by omega
        omega
      exact putnam_2009_b6_lt_sq_of_lt _ _ hrpos htr
    have htarget_mod : (((t + t : ℕ) : ℤ)) % (r ^ 2) = ((t + t : ℕ) : ℤ) := by
      exact Int.emod_eq_of_lt (by positivity) htarget_lt_rsq
    refine ⟨a, ?_, ?_, ?_⟩
    · simp [a]
    · norm_num [a]
    · rintro ⟨i, hi⟩
      have hilow : 1 ≤ i := hi.1
      by_cases hi1 : i = 1
      · subst i
        left
        refine ⟨0, 2 * k, by norm_num, ?_⟩
        simp [a]
      by_cases hi2 : i = 2
      · subst i
        left
        refine ⟨1, k + 1, by norm_num, ?_⟩
        simp [a]
      by_cases hi3 : i = 3
      · subst i
        left
        refine ⟨2, 0, by norm_num, ?_⟩
        simpa [a, r, add_assoc] using putnam_2009_b6_square k
      by_cases hi4 : i = 4
      · subst i
        left
        refine ⟨0, k * (2 * t + 1), by norm_num, ?_⟩
        simp [a, r, pow_mul]
      by_cases hi5 : i = 5
      · subst i
        right
        refine ⟨4, 3, by norm_num, by norm_num, ?_, ?_, ?_⟩
        · simp [a, r]
        · exact pow_pos hrpos 2
        · simp [a]
      by_cases hi6 : i = 6
      · subst i
        left
        refine ⟨0, k, by norm_num, ?_⟩
        simp [a, r]
      by_cases hi7 : i = 7
      · subst i
        right
        refine ⟨5, 6, by norm_num, by norm_num, ?_, ?_, ?_⟩
        · rw [ha5]
          exact putnam_2009_b6_linear_remainder_pos r ((2 : ℤ) * t + 1) hmpos hm_lt
        · simp [a, r]
        · simp [a]
      · right
        refine ⟨7, 3, ?_, ?_, ?_, ?_, ?_⟩
        · change 7 < i
          omega
        · change 3 < i
          omega
        · rw [ha7]
          have hposz : (0 : ℤ) < ((t + t : ℕ) : ℤ) := by exact_mod_cast npos
          omega
        · exact pow_pos hrpos 2
        · have hnot0 : i ≠ 0 := by omega
          simp [a, hnot0, hi1, hi2, hi3, hi4, hi5, hi6, hi7]
          have hseven : (((r - 1) ^ (2 * t + 1)) % (r ^ 2)) % (r - 1) =
              ((t + t : ℕ) : ℤ) := by
            have hseven' : (((r - 1) ^ (2 * t + 1)) % (r ^ 2)) % (r - 1) =
                ((2 : ℤ) * t + 1) - 1 := by
              simpa [a] using ha7
            rw [hseven']
            omega
          rw [hseven]
          exact htarget_mod.symm
  · rcases hodd with ⟨t, rfl⟩
    let k : ℕ := 2 * t + 1
    let r : ℤ := (2 : ℤ) ^ k + 1
    let a : ℕ → ℤ := fun i =>
      if i = 0 then 0
      else if i = 1 then (2 : ℤ) ^ (2 * k)
      else if i = 2 then (2 : ℤ) ^ (2 * k) + (2 : ℤ) ^ (k + 1)
      else if i = 3 then r ^ 2
      else if i = 4 then (r - 1) ^ (2 * t + 1)
      else if i = 5 then ((r - 1) ^ (2 * t + 1)) % (r ^ 2)
      else if i = 6 then r - 1
      else if i = 7 then (((r - 1) ^ (2 * t + 1)) % (r ^ 2)) % (r - 1)
      else ((2 * t + 1 : ℕ) : ℤ)
    have hrpos : 0 < r := by
      dsimp [r]
      positivity
    have hm_lt : ((2 : ℤ) * t + 1) < r := by
      dsimp [r, k]
      have hlt : (((2 * t + 1 : ℕ) : ℤ)) < (2 : ℤ) ^ (2 * t + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self : (2 * t + 1) < 2 ^ (2 * t + 1))
      omega
    have hmpos : 0 < ((2 : ℤ) * t + 1) := by omega
    have ha5 : a 5 = ((2 : ℤ) * t + 1) * r - 1 := by
      simpa [a] using putnam_2009_b6_pow_emod_sq_eq r t hrpos hm_lt
    have ha7 : a 7 = ((2 : ℤ) * t + 1) - 1 := by
      have hlin := putnam_2009_b6_linear_emod_pred_eq r ((2 : ℤ) * t + 1) hmpos hm_lt
      calc
        a 7 = (((r - 1) ^ (2 * t + 1)) % (r ^ 2)) % (r - 1) := by simp [a]
        _ = (((2 : ℤ) * t + 1) * r - 1) % (r - 1) := by
          rw [putnam_2009_b6_pow_emod_sq_eq r t hrpos hm_lt]
        _ = ((2 : ℤ) * t + 1) - 1 := hlin
    have htarget_lt_rsq : (((2 * t + 1 : ℕ) : ℤ)) < r ^ 2 := by
      have htr : (((2 * t + 1 : ℕ) : ℤ)) < r := by
        simpa using hm_lt
      exact putnam_2009_b6_lt_sq_of_lt _ _ hrpos htr
    have htarget_mod : (((2 * t + 1 : ℕ) : ℤ)) % (r ^ 2) = ((2 * t + 1 : ℕ) : ℤ) := by
      exact Int.emod_eq_of_lt (by positivity) htarget_lt_rsq
    refine ⟨a, ?_, ?_, ?_⟩
    · simp [a]
    · norm_num [a]
    · rintro ⟨i, hi⟩
      have hilow : 1 ≤ i := hi.1
      by_cases hi1 : i = 1
      · subst i
        left
        refine ⟨0, 2 * k, by norm_num, ?_⟩
        simp [a]
      by_cases hi2 : i = 2
      · subst i
        left
        refine ⟨1, k + 1, by norm_num, ?_⟩
        simp [a]
      by_cases hi3 : i = 3
      · subst i
        left
        refine ⟨2, 0, by norm_num, ?_⟩
        simpa [a, r, add_assoc] using putnam_2009_b6_square k
      by_cases hi4 : i = 4
      · subst i
        left
        refine ⟨0, k * (2 * t + 1), by norm_num, ?_⟩
        simp [a, r, pow_mul]
      by_cases hi5 : i = 5
      · subst i
        right
        refine ⟨4, 3, by norm_num, by norm_num, ?_, ?_, ?_⟩
        · simp [a, r]
        · exact pow_pos hrpos 2
        · simp [a]
      by_cases hi6 : i = 6
      · subst i
        left
        refine ⟨0, k, by norm_num, ?_⟩
        simp [a, r]
      by_cases hi7 : i = 7
      · subst i
        right
        refine ⟨5, 6, by norm_num, by norm_num, ?_, ?_, ?_⟩
        · rw [ha5]
          exact putnam_2009_b6_linear_remainder_pos r ((2 : ℤ) * t + 1) hmpos hm_lt
        · simp [a, r]
        · simp [a]
      by_cases hi8 : i = 8
      · subst i
        left
        refine ⟨7, 0, by norm_num, ?_⟩
        rw [ha7]
        simp [a]
      · right
        refine ⟨8, 3, ?_, ?_, ?_, ?_, ?_⟩
        · change 8 < i
          omega
        · change 3 < i
          omega
        · simp [a]
        · exact pow_pos hrpos 2
        · have hnot0 : i ≠ 0 := by omega
          simp [a, hnot0, hi1, hi2, hi3, hi4, hi5, hi6, hi7]
          exact htarget_mod.symm
