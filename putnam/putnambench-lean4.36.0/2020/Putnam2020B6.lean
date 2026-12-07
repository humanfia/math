import Mathlib

open Filter Topology Set

private noncomputable abbrev putnam_2020_b6_alpha : ℝ := Real.sqrt 2 - 1

private noncomputable abbrev putnam_2020_b6_beta : ℝ := 2 + putnam_2020_b6_alpha

private noncomputable abbrev putnam_2020_b6_floor (n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) * putnam_2020_b6_alpha)

private def putnam_2020_b6_eps (j : ℕ) : ℤ :=
  if Even j then 1 else -1

private noncomputable def putnam_2020_b6_psum (n : ℕ) : ℤ :=
  ∑ t ∈ Finset.range n, putnam_2020_b6_eps (putnam_2020_b6_floor (t + 1))

private noncomputable def putnam_2020_b6_dsum (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range m,
    putnam_2020_b6_eps j *
      ((putnam_2020_b6_floor (j + 1) - putnam_2020_b6_floor j : ℕ) : ℤ)

private noncomputable def putnam_2020_b6_twosum (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range m, putnam_2020_b6_eps j * (2 : ℤ)

private lemma putnam_2020_b6_alpha_pos : 0 < putnam_2020_b6_alpha := by
  dsimp [putnam_2020_b6_alpha]
  nlinarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)]

private lemma putnam_2020_b6_alpha_nonneg : 0 ≤ putnam_2020_b6_alpha :=
  putnam_2020_b6_alpha_pos.le

private lemma putnam_2020_b6_alpha_lt_one : putnam_2020_b6_alpha < 1 := by
  dsimp [putnam_2020_b6_alpha]
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  linarith

private lemma putnam_2020_b6_beta_pos : 0 < putnam_2020_b6_beta := by
  dsimp [putnam_2020_b6_beta, putnam_2020_b6_alpha]
  nlinarith [Real.sqrt_nonneg 2]

private lemma putnam_2020_b6_beta_nonneg : 0 ≤ putnam_2020_b6_beta :=
  putnam_2020_b6_beta_pos.le

private lemma putnam_2020_b6_beta_mul_alpha :
    putnam_2020_b6_beta * putnam_2020_b6_alpha = 1 := by
  dsimp [putnam_2020_b6_beta]
  have h : putnam_2020_b6_alpha ^ 2 + 2 * putnam_2020_b6_alpha = 1 := by
    dsimp [putnam_2020_b6_alpha]
    have hsq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith [h]

private lemma putnam_2020_b6_alpha_mul_beta :
    putnam_2020_b6_alpha * putnam_2020_b6_beta = 1 := by
  rw [mul_comm, putnam_2020_b6_beta_mul_alpha]

private lemma putnam_2020_b6_alpha_irr : Irrational putnam_2020_b6_alpha := by
  have h : Irrational (Real.sqrt 2 + (-1 : ℤ)) := irrational_sqrt_two.add_intCast (-1)
  convert h using 1
  dsimp [putnam_2020_b6_alpha]
  ring

private lemma putnam_2020_b6_alpha_nat_mul_ne_nat {j k : ℕ} (hj : j ≠ 0) :
    (j : ℝ) * putnam_2020_b6_alpha ≠ k := by
  exact (putnam_2020_b6_alpha_irr.natCast_mul hj).ne_nat k

private lemma putnam_2020_b6_beta_irr : Irrational putnam_2020_b6_beta := by
  have h : Irrational (Real.sqrt 2 + (1 : ℤ)) := irrational_sqrt_two.add_intCast 1
  convert h using 1
  dsimp [putnam_2020_b6_beta, putnam_2020_b6_alpha]
  ring

private lemma putnam_2020_b6_beta_nat_mul_ne_nat {j k : ℕ} (hj : j ≠ 0) :
    (j : ℝ) * putnam_2020_b6_beta ≠ k := by
  exact (putnam_2020_b6_beta_irr.natCast_mul hj).ne_nat k

private lemma putnam_2020_b6_floor_mono {i j : ℕ} (hij : i ≤ j) :
    putnam_2020_b6_floor i ≤ putnam_2020_b6_floor j := by
  dsimp [putnam_2020_b6_floor]
  exact Nat.floor_mono
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) putnam_2020_b6_alpha_nonneg)

private lemma putnam_2020_b6_floor_succ_le_add_one (j : ℕ) :
    putnam_2020_b6_floor (j + 1) ≤ putnam_2020_b6_floor j + 1 := by
  dsimp [putnam_2020_b6_floor]
  have hnon : 0 ≤ ((j + 1 : ℕ) : ℝ) * putnam_2020_b6_alpha :=
    mul_nonneg (by positivity) putnam_2020_b6_alpha_nonneg
  have hlt_floor :
      (j : ℝ) * putnam_2020_b6_alpha <
        (Nat.floor ((j : ℝ) * putnam_2020_b6_alpha) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hlt :
      (((j + 1 : ℕ) : ℝ) * putnam_2020_b6_alpha) <
        (Nat.floor ((j : ℝ) * putnam_2020_b6_alpha) : ℝ) + 2 := by
    have :
        (((j + 1 : ℕ) : ℝ) * putnam_2020_b6_alpha) =
          (j : ℝ) * putnam_2020_b6_alpha + putnam_2020_b6_alpha := by
      dsimp [putnam_2020_b6_alpha]
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [this]
    nlinarith [putnam_2020_b6_alpha_lt_one, hlt_floor]
  have hf_lt :
      Nat.floor (((j + 1 : ℕ) : ℝ) * putnam_2020_b6_alpha) <
        Nat.floor ((j : ℝ) * putnam_2020_b6_alpha) + 2 := by
    exact (Nat.floor_lt hnon).mpr (by simpa [Nat.cast_add, Nat.cast_ofNat] using hlt)
  omega

private lemma putnam_2020_b6_floor_succ_sub_eq_zero_or_one (j : ℕ) :
    putnam_2020_b6_floor (j + 1) - putnam_2020_b6_floor j = 0 ∨
      putnam_2020_b6_floor (j + 1) - putnam_2020_b6_floor j = 1 := by
  have hmono : putnam_2020_b6_floor j ≤ putnam_2020_b6_floor (j + 1) :=
    putnam_2020_b6_floor_mono (Nat.le_succ j)
  have hle : putnam_2020_b6_floor (j + 1) ≤ putnam_2020_b6_floor j + 1 :=
    putnam_2020_b6_floor_succ_le_add_one j
  omega

private lemma putnam_2020_b6_floor_lt_self {n : ℕ} (hn : 0 < n) :
    putnam_2020_b6_floor n < n := by
  dsimp [putnam_2020_b6_floor]
  have hnon : 0 ≤ (n : ℝ) * putnam_2020_b6_alpha :=
    mul_nonneg (by positivity) putnam_2020_b6_alpha_nonneg
  have hlt : (n : ℝ) * putnam_2020_b6_alpha < n := by
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith [putnam_2020_b6_alpha_lt_one,
      mul_pos hnreal putnam_2020_b6_alpha_pos]
  exact (Nat.floor_lt hnon).mpr hlt

private lemma putnam_2020_b6_floor_le_self (n : ℕ) :
    putnam_2020_b6_floor n ≤ n := by
  by_cases hn : n = 0
  · simp [hn, putnam_2020_b6_floor]
  · exact (putnam_2020_b6_floor_lt_self (Nat.pos_of_ne_zero hn)).le

private lemma putnam_2020_b6_floor_beta (j : ℕ) :
    Nat.floor ((j : ℝ) * putnam_2020_b6_beta) =
      2 * j + putnam_2020_b6_floor j := by
  apply Nat.cast_injective (R := ℤ)
  have hnon_beta : 0 ≤ (j : ℝ) * putnam_2020_b6_beta :=
    mul_nonneg (by positivity) putnam_2020_b6_beta_nonneg
  have hnon_alpha : 0 ≤ (j : ℝ) * putnam_2020_b6_alpha :=
    mul_nonneg (by positivity) putnam_2020_b6_alpha_nonneg
  change
    ((Nat.floor ((j : ℝ) * putnam_2020_b6_beta) : ℕ) : ℤ) =
      ((2 * j + putnam_2020_b6_floor j : ℕ) : ℤ)
  rw [Int.natCast_floor_eq_floor hnon_beta]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [Int.natCast_floor_eq_floor hnon_alpha]
  have h :
      (j : ℝ) * putnam_2020_b6_beta =
        (2 * j : ℕ) + (j : ℝ) * putnam_2020_b6_alpha := by
    dsimp [putnam_2020_b6_beta]
    norm_num
    ring
  rw [h, Int.floor_natCast_add]
  norm_num [putnam_2020_b6_floor]

private lemma putnam_2020_b6_block_len_eq (m : ℕ) :
    Nat.floor (((m + 1 : ℕ) : ℝ) * putnam_2020_b6_beta) -
        Nat.floor ((m : ℝ) * putnam_2020_b6_beta) =
      2 + (putnam_2020_b6_floor (m + 1) - putnam_2020_b6_floor m) := by
  have hmono : putnam_2020_b6_floor m ≤ putnam_2020_b6_floor (m + 1) :=
    putnam_2020_b6_floor_mono (Nat.le_succ m)
  rw [putnam_2020_b6_floor_beta (m + 1), putnam_2020_b6_floor_beta m]
  omega

private lemma putnam_2020_b6_eps_of_even {j : ℕ} (h : Even j) :
    putnam_2020_b6_eps j = 1 := by
  simp [putnam_2020_b6_eps, h]

private lemma putnam_2020_b6_eps_of_odd {j : ℕ} (h : Odd j) :
    putnam_2020_b6_eps j = -1 := by
  have hn : ¬Even j := Nat.not_even_iff_odd.mpr h
  simp [putnam_2020_b6_eps, hn]

private lemma putnam_2020_b6_eps_two_mul_add (t b : ℕ) :
    putnam_2020_b6_eps (2 * t + b) = putnam_2020_b6_eps b := by
  dsimp [putnam_2020_b6_eps]
  have hiff : Even (2 * t + b) ↔ Even b := by
    rw [Nat.even_add]
    simp
  by_cases hb : Even b <;> simp [hiff, hb]

private lemma putnam_2020_b6_psum_succ (n : ℕ) :
    putnam_2020_b6_psum (n + 1) =
      putnam_2020_b6_psum n + putnam_2020_b6_eps (putnam_2020_b6_floor (n + 1)) := by
  unfold putnam_2020_b6_psum
  rw [Finset.sum_range_succ]

private lemma putnam_2020_b6_dsum_succ (m : ℕ) :
    putnam_2020_b6_dsum (m + 1) =
      putnam_2020_b6_dsum m +
        putnam_2020_b6_eps m *
          ((putnam_2020_b6_floor (m + 1) - putnam_2020_b6_floor m : ℕ) : ℤ) := by
  unfold putnam_2020_b6_dsum
  rw [Finset.sum_range_succ]

private lemma putnam_2020_b6_twosum_succ (m : ℕ) :
    putnam_2020_b6_twosum (m + 1) =
      putnam_2020_b6_twosum m + putnam_2020_b6_eps m * (2 : ℤ) := by
  unfold putnam_2020_b6_twosum
  rw [Finset.sum_range_succ]

private lemma putnam_2020_b6_twosum_eq (m : ℕ) :
    putnam_2020_b6_twosum m = if Even m then 0 else 2 := by
  induction m with
  | zero =>
      simp [putnam_2020_b6_twosum]
  | succ m ih =>
      rw [putnam_2020_b6_twosum_succ, ih]
      rcases Nat.even_or_odd m with he | ho
      · have hsucc_odd : Odd (m + 1) := Even.add_one he
        have hsucc_not_even : ¬Even (m + 1) := Nat.not_even_iff_odd.mpr hsucc_odd
        simp [he, hsucc_not_even, putnam_2020_b6_eps_of_even he]
      · have hsucc_even : Even (m + 1) := Odd.add_one ho
        have hmne : ¬Even m := Nat.not_even_iff_odd.mpr ho
        simp [hmne, hsucc_even, putnam_2020_b6_eps_of_odd ho]

private lemma putnam_2020_b6_floor_beta_floor_le_self (n : ℕ) :
    Nat.floor ((putnam_2020_b6_floor n : ℝ) * putnam_2020_b6_beta) ≤ n := by
  have ha_le :
      (putnam_2020_b6_floor n : ℝ) ≤ (n : ℝ) * putnam_2020_b6_alpha := by
    simpa [putnam_2020_b6_floor] using
      (Nat.floor_le
        (mul_nonneg (by positivity : 0 ≤ (n : ℝ)) putnam_2020_b6_alpha_nonneg) :
        (Nat.floor ((n : ℝ) * putnam_2020_b6_alpha) : ℝ) ≤
          (n : ℝ) * putnam_2020_b6_alpha)
  have hle : (putnam_2020_b6_floor n : ℝ) * putnam_2020_b6_beta ≤ n := by
    have hmul := mul_le_mul_of_nonneg_right ha_le putnam_2020_b6_beta_nonneg
    have hx : ((n : ℝ) * putnam_2020_b6_alpha) * putnam_2020_b6_beta = n := by
      rw [mul_assoc, putnam_2020_b6_alpha_mul_beta, mul_one]
    linarith
  exact Nat.floor_le_of_le hle

private lemma putnam_2020_b6_floor_beta_floor_lt_self {n : ℕ} (hn : 0 < n) :
    Nat.floor ((putnam_2020_b6_floor n : ℝ) * putnam_2020_b6_beta) < n := by
  by_cases hm0 : putnam_2020_b6_floor n = 0
  · rw [hm0]
    simpa using hn
  · have hlt_floor :
        (Nat.floor ((putnam_2020_b6_floor n : ℝ) * putnam_2020_b6_beta) : ℝ) <
          (putnam_2020_b6_floor n : ℝ) * putnam_2020_b6_beta := by
      have hne :
          ((Nat.floor ((putnam_2020_b6_floor n : ℝ) * putnam_2020_b6_beta) : ℝ)) ≠
            (putnam_2020_b6_floor n : ℝ) * putnam_2020_b6_beta := by
        intro heq
        exact putnam_2020_b6_beta_nat_mul_ne_nat hm0 heq.symm
      exact lt_of_le_of_ne
        (Nat.floor_le (mul_nonneg (by positivity) putnam_2020_b6_beta_nonneg)) hne
    have ha_le :
        (putnam_2020_b6_floor n : ℝ) ≤ (n : ℝ) * putnam_2020_b6_alpha := by
      simpa [putnam_2020_b6_floor] using
        (Nat.floor_le
          (mul_nonneg (by positivity : 0 ≤ (n : ℝ)) putnam_2020_b6_alpha_nonneg) :
          (Nat.floor ((n : ℝ) * putnam_2020_b6_alpha) : ℝ) ≤
            (n : ℝ) * putnam_2020_b6_alpha)
    have hle : (putnam_2020_b6_floor n : ℝ) * putnam_2020_b6_beta ≤ n := by
      have hmul := mul_le_mul_of_nonneg_right ha_le putnam_2020_b6_beta_nonneg
      have hx : ((n : ℝ) * putnam_2020_b6_alpha) * putnam_2020_b6_beta = n := by
        rw [mul_assoc, putnam_2020_b6_alpha_mul_beta, mul_one]
      linarith
    have hlt :
        (Nat.floor ((putnam_2020_b6_floor n : ℝ) * putnam_2020_b6_beta) : ℝ) < n :=
      lt_of_lt_of_le hlt_floor hle
    exact_mod_cast hlt

private lemma putnam_2020_b6_self_le_upper (k : ℕ) :
    k ≤ Nat.floor ((((putnam_2020_b6_floor k) + 1 : ℕ) : ℝ) *
      putnam_2020_b6_beta) := by
  have hnon : 0 ≤ (k : ℝ) * putnam_2020_b6_alpha :=
    mul_nonneg (by positivity) putnam_2020_b6_alpha_nonneg
  have hiff := (Nat.floor_eq_iff hnon).mp
    (show Nat.floor ((k : ℝ) * putnam_2020_b6_alpha) =
      putnam_2020_b6_floor k by rfl)
  have hlt : (k : ℝ) <
      (((putnam_2020_b6_floor k) + 1 : ℕ) : ℝ) * putnam_2020_b6_beta := by
    have hmul := mul_lt_mul_of_pos_right hiff.2 putnam_2020_b6_beta_pos
    have hx : ((k : ℝ) * putnam_2020_b6_alpha) * putnam_2020_b6_beta = k := by
      rw [mul_assoc, putnam_2020_b6_alpha_mul_beta, mul_one]
    simpa [Nat.cast_add, Nat.cast_one] using
      (by linarith : (k : ℝ) <
        ((putnam_2020_b6_floor k : ℝ) + 1) * putnam_2020_b6_beta)
  exact Nat.le_floor (le_of_lt hlt)

private lemma putnam_2020_b6_increment_one_floor_beta (m : ℕ)
    (hinc : putnam_2020_b6_floor (m + 1) = putnam_2020_b6_floor m + 1) :
    Nat.floor ((putnam_2020_b6_floor (m + 1) : ℝ) * putnam_2020_b6_beta) = m := by
  apply (Nat.floor_eq_iff (mul_nonneg (by positivity) putnam_2020_b6_beta_nonneg)).mpr
  constructor
  · have hlt_floor :
        (m : ℝ) * putnam_2020_b6_alpha < (putnam_2020_b6_floor m : ℝ) + 1 := by
      simpa [putnam_2020_b6_floor] using
        (Nat.lt_floor_add_one ((m : ℝ) * putnam_2020_b6_alpha))
    have hlt :
        (m : ℝ) * putnam_2020_b6_alpha < (putnam_2020_b6_floor (m + 1) : ℝ) := by
      rw [hinc]
      simpa [Nat.cast_add, Nat.cast_one] using hlt_floor
    have hmul := mul_lt_mul_of_pos_right hlt putnam_2020_b6_beta_pos
    have hm : ((m : ℝ) * putnam_2020_b6_alpha) * putnam_2020_b6_beta = m := by
      rw [mul_assoc, putnam_2020_b6_alpha_mul_beta, mul_one]
    have ht : ((putnam_2020_b6_floor (m + 1) : ℝ) * putnam_2020_b6_beta) > (m : ℝ) := by
      linarith
    exact le_of_lt ht
  · have hle_floor :
        (putnam_2020_b6_floor (m + 1) : ℝ) ≤
          ((m + 1 : ℕ) : ℝ) * putnam_2020_b6_alpha := by
      simpa [putnam_2020_b6_floor] using
        (Nat.floor_le
          (mul_nonneg (by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ))
            putnam_2020_b6_alpha_nonneg) :
          (Nat.floor (((m + 1 : ℕ) : ℝ) * putnam_2020_b6_alpha) : ℝ) ≤
            (((m + 1 : ℕ) : ℝ) * putnam_2020_b6_alpha))
    have hne :
        ((m + 1 : ℕ) : ℝ) * putnam_2020_b6_alpha ≠
          (putnam_2020_b6_floor (m + 1) : ℕ) := by
      exact putnam_2020_b6_alpha_nat_mul_ne_nat (Nat.succ_ne_zero m)
    have hlt_alpha :
        (putnam_2020_b6_floor (m + 1) : ℝ) <
          ((m + 1 : ℕ) : ℝ) * putnam_2020_b6_alpha :=
      lt_of_le_of_ne hle_floor hne.symm
    have hmul := mul_lt_mul_of_pos_right hlt_alpha putnam_2020_b6_beta_pos
    have hm :
        ((((m + 1 : ℕ) : ℝ) * putnam_2020_b6_alpha) * putnam_2020_b6_beta) =
          (m : ℝ) + 1 := by
      rw [mul_assoc, putnam_2020_b6_alpha_mul_beta, mul_one]
      norm_num
    have ht :
        (putnam_2020_b6_floor (m + 1) : ℝ) * putnam_2020_b6_beta < (m : ℝ) + 1 := by
      linarith
    simpa [Nat.cast_add, Nat.cast_one] using ht

private lemma putnam_2020_b6_odd_next_of_increment {m : ℕ} (hm_odd : Odd m)
    (hinc : putnam_2020_b6_floor (m + 1) = putnam_2020_b6_floor m + 1) :
    Odd (putnam_2020_b6_floor (putnam_2020_b6_floor m + 1)) := by
  have hf := putnam_2020_b6_increment_one_floor_beta m hinc
  have hfb := putnam_2020_b6_floor_beta (putnam_2020_b6_floor (m + 1))
  rw [hf] at hfb
  have hm_eq :
      m = 2 * (putnam_2020_b6_floor (m + 1)) +
        putnam_2020_b6_floor (putnam_2020_b6_floor (m + 1)) := hfb
  have hsum_odd :
      Odd (2 * (putnam_2020_b6_floor (m + 1)) +
        putnam_2020_b6_floor (putnam_2020_b6_floor (m + 1))) := by
    rw [← hm_eq]
    exact hm_odd
  have heven_two : Even (2 * (putnam_2020_b6_floor (m + 1))) :=
    ⟨putnam_2020_b6_floor (m + 1), by ring⟩
  have hodd_tail : Odd (putnam_2020_b6_floor (putnam_2020_b6_floor (m + 1))) := by
    have hnot_sum_even :
        ¬Even (2 * (putnam_2020_b6_floor (m + 1)) +
          putnam_2020_b6_floor (putnam_2020_b6_floor (m + 1))) :=
      Nat.not_even_iff_odd.mpr hsum_odd
    have hnot_tail_even :
        ¬Even (putnam_2020_b6_floor (putnam_2020_b6_floor (m + 1))) := by
      intro ht
      exact hnot_sum_even (Even.add heven_two ht)
    exact Nat.not_even_iff_odd.mp hnot_tail_even
  simpa [hinc] using hodd_tail

private lemma putnam_2020_b6_eps_increment_one (m : ℕ)
    (hinc : putnam_2020_b6_floor (m + 1) = putnam_2020_b6_floor m + 1) :
    putnam_2020_b6_eps m =
      putnam_2020_b6_eps (putnam_2020_b6_floor (putnam_2020_b6_floor m + 1)) := by
  have hf := putnam_2020_b6_increment_one_floor_beta m hinc
  have hfb := putnam_2020_b6_floor_beta (putnam_2020_b6_floor (m + 1))
  rw [hf] at hfb
  have hm :
      m = 2 * (putnam_2020_b6_floor (m + 1)) +
        putnam_2020_b6_floor (putnam_2020_b6_floor (m + 1)) := hfb
  have h1 :
      putnam_2020_b6_eps m =
        putnam_2020_b6_eps
          (2 * (putnam_2020_b6_floor (m + 1)) +
            putnam_2020_b6_floor (putnam_2020_b6_floor (m + 1))) :=
    congrArg putnam_2020_b6_eps hm
  calc
    putnam_2020_b6_eps m =
        putnam_2020_b6_eps
          (2 * (putnam_2020_b6_floor (m + 1)) +
            putnam_2020_b6_floor (putnam_2020_b6_floor (m + 1))) := h1
    _ = putnam_2020_b6_eps
        (putnam_2020_b6_floor (putnam_2020_b6_floor (m + 1))) :=
          putnam_2020_b6_eps_two_mul_add _ _
    _ = putnam_2020_b6_eps
        (putnam_2020_b6_floor (putnam_2020_b6_floor m + 1)) := by rw [hinc]

private lemma putnam_2020_b6_dsum_eq_psum_floor (m : ℕ) :
    putnam_2020_b6_dsum m = putnam_2020_b6_psum (putnam_2020_b6_floor m) := by
  induction m with
  | zero =>
      simp [putnam_2020_b6_dsum, putnam_2020_b6_psum, putnam_2020_b6_floor]
  | succ m ih =>
      rw [putnam_2020_b6_dsum_succ, ih]
      have hcases := putnam_2020_b6_floor_succ_sub_eq_zero_or_one m
      rcases hcases with hzero | hone
      · have hsame : putnam_2020_b6_floor (m + 1) = putnam_2020_b6_floor m := by
          have hmono : putnam_2020_b6_floor m ≤ putnam_2020_b6_floor (m + 1) :=
            putnam_2020_b6_floor_mono (Nat.le_succ m)
          omega
        simp [hsame]
      · have hinc : putnam_2020_b6_floor (m + 1) = putnam_2020_b6_floor m + 1 := by
          have hmono : putnam_2020_b6_floor m ≤ putnam_2020_b6_floor (m + 1) :=
            putnam_2020_b6_floor_mono (Nat.le_succ m)
          omega
        simp [hone]
        rw [hinc, putnam_2020_b6_psum_succ]
        rw [putnam_2020_b6_eps_increment_one m hinc]

private lemma putnam_2020_b6_psum_block (n : ℕ) :
    putnam_2020_b6_psum n =
      putnam_2020_b6_dsum (putnam_2020_b6_floor n) +
        putnam_2020_b6_twosum (putnam_2020_b6_floor n) +
          putnam_2020_b6_eps (putnam_2020_b6_floor n) *
            ((n - Nat.floor ((putnam_2020_b6_floor n : ℝ) * putnam_2020_b6_beta) : ℕ) : ℤ) := by
  induction n with
  | zero =>
      simp [putnam_2020_b6_psum, putnam_2020_b6_dsum, putnam_2020_b6_twosum,
        putnam_2020_b6_floor]
  | succ n ih =>
      rw [putnam_2020_b6_psum_succ, ih]
      have hcases := putnam_2020_b6_floor_succ_sub_eq_zero_or_one n
      rcases hcases with hzero | hone
      · have hsame : putnam_2020_b6_floor (n + 1) = putnam_2020_b6_floor n := by
          have hmono : putnam_2020_b6_floor n ≤ putnam_2020_b6_floor (n + 1) :=
            putnam_2020_b6_floor_mono (Nat.le_succ n)
          omega
        rw [hsame]
        have hq :
            Nat.floor ((putnam_2020_b6_floor n : ℝ) * putnam_2020_b6_beta) ≤ n :=
          putnam_2020_b6_floor_beta_floor_le_self n
        have hsub :
            n + 1 - Nat.floor ((putnam_2020_b6_floor n : ℝ) * putnam_2020_b6_beta) =
              (n - Nat.floor ((putnam_2020_b6_floor n : ℝ) * putnam_2020_b6_beta)) + 1 := by
          omega
        rw [hsub]
        norm_num [Nat.cast_add]
        ring
      · have hinc :
            putnam_2020_b6_floor (n + 1) = putnam_2020_b6_floor n + 1 := by
          have hmono : putnam_2020_b6_floor n ≤ putnam_2020_b6_floor (n + 1) :=
            putnam_2020_b6_floor_mono (Nat.le_succ n)
          omega
        have hqnext :
            Nat.floor ((putnam_2020_b6_floor (n + 1) : ℝ) * putnam_2020_b6_beta) = n :=
          putnam_2020_b6_increment_one_floor_beta n hinc
        have hqnext' :
            Nat.floor (((putnam_2020_b6_floor n + 1 : ℕ) : ℝ) * putnam_2020_b6_beta) = n := by
          simpa [hinc] using hqnext
        have hlen := putnam_2020_b6_block_len_eq (putnam_2020_b6_floor n)
        rw [hqnext'] at hlen
        rw [hinc, putnam_2020_b6_dsum_succ, putnam_2020_b6_twosum_succ, hqnext']
        have hpartial :
            n - Nat.floor ((putnam_2020_b6_floor n : ℝ) * putnam_2020_b6_beta) =
              2 + (putnam_2020_b6_floor (putnam_2020_b6_floor n + 1) -
                putnam_2020_b6_floor (putnam_2020_b6_floor n)) := by
          exact hlen
        rw [hpartial]
        norm_num [Nat.cast_add]
        ring

private lemma putnam_2020_b6_floor_one : putnam_2020_b6_floor 1 = 0 := by
  dsimp [putnam_2020_b6_floor]
  simpa using (Nat.floor_eq_iff putnam_2020_b6_alpha_nonneg).mpr
    (show ((0 : ℕ) : ℝ) ≤ putnam_2020_b6_alpha ∧
        putnam_2020_b6_alpha < ((0 : ℕ) : ℝ) + 1 by
  constructor
  · norm_num
  · simpa using putnam_2020_b6_alpha_lt_one)

private lemma putnam_2020_b6_psum_nonneg_aux (n : ℕ) :
    0 ≤ putnam_2020_b6_psum n ∧
      (Odd (putnam_2020_b6_floor (n + 1)) → (1 : ℤ) ≤ putnam_2020_b6_psum n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn0 : n = 0
      · subst n
        constructor
        · simp [putnam_2020_b6_psum]
        · intro hodd
          rw [putnam_2020_b6_floor_one] at hodd
          norm_num at hodd
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        let m := putnam_2020_b6_floor n
        let p := putnam_2020_b6_floor m
        have hmlt : m < n := by simpa [m] using putnam_2020_b6_floor_lt_self hnpos
        have hplt : p < n := by
          have hplem : p ≤ m := by simpa [p] using putnam_2020_b6_floor_le_self m
          omega
        have ihp := ih p hplt
        have hblock := putnam_2020_b6_psum_block n
        have hblock' :
            putnam_2020_b6_psum n =
              putnam_2020_b6_psum p + putnam_2020_b6_twosum m +
                putnam_2020_b6_eps m *
                  ((n - Nat.floor ((m : ℝ) * putnam_2020_b6_beta) : ℕ) : ℤ) := by
          rw [putnam_2020_b6_dsum_eq_psum_floor] at hblock
          simpa [m, p] using hblock
        rcases Nat.even_or_odd m with hm_even | hm_odd
        · have heps : putnam_2020_b6_eps m = 1 := putnam_2020_b6_eps_of_even hm_even
          have htwo : putnam_2020_b6_twosum m = 0 := by
            simpa [hm_even] using putnam_2020_b6_twosum_eq m
          have hq_lt : Nat.floor ((m : ℝ) * putnam_2020_b6_beta) < n := by
            simpa [m] using putnam_2020_b6_floor_beta_floor_lt_self hnpos
          have hr1 :
              (1 : ℤ) ≤ ((n - Nat.floor ((m : ℝ) * putnam_2020_b6_beta) : ℕ) : ℤ) := by
            exact_mod_cast (by omega :
              1 ≤ n - Nat.floor ((m : ℝ) * putnam_2020_b6_beta))
          constructor
          · rw [hblock', heps, htwo]
            have hrnon :
                (0 : ℤ) ≤ ((n - Nat.floor ((m : ℝ) * putnam_2020_b6_beta) : ℕ) : ℤ) := by
              exact_mod_cast Nat.zero_le _
            linarith [ihp.1, hrnon]
          · intro _
            rw [hblock', heps, htwo]
            linarith [ihp.1, hr1]
        · have heps : putnam_2020_b6_eps m = -1 := putnam_2020_b6_eps_of_odd hm_odd
          have hm_not_even : ¬Even m := Nat.not_even_iff_odd.mpr hm_odd
          have htwo : putnam_2020_b6_twosum m = 2 := by
            simpa [hm_not_even] using putnam_2020_b6_twosum_eq m
          have hq_le : Nat.floor ((m : ℝ) * putnam_2020_b6_beta) ≤ n := by
            simpa [m] using putnam_2020_b6_floor_beta_floor_le_self n
          have hupper :
              n ≤ Nat.floor ((((m) + 1 : ℕ) : ℝ) * putnam_2020_b6_beta) := by
            simpa [m] using putnam_2020_b6_self_le_upper n
          have hlen := putnam_2020_b6_block_len_eq m
          have hrle :
              n - Nat.floor ((m : ℝ) * putnam_2020_b6_beta) ≤
                2 + (putnam_2020_b6_floor (m + 1) - putnam_2020_b6_floor m) := by
            omega
          rcases putnam_2020_b6_floor_succ_sub_eq_zero_or_one m with hdzero | hdone
          · have hrle2 :
                n - Nat.floor ((m : ℝ) * putnam_2020_b6_beta) ≤ 2 := by
              omega
            constructor
            · rw [hblock', heps, htwo]
              have hrint :
                  ((n - Nat.floor ((m : ℝ) * putnam_2020_b6_beta) : ℕ) : ℤ) ≤ 2 := by
                exact_mod_cast hrle2
              linarith [ihp.1, hrint]
            · intro hnext
              have hsame_next : putnam_2020_b6_floor (n + 1) = m := by
                rcases putnam_2020_b6_floor_succ_sub_eq_zero_or_one n with hnz | hno
                · have hmono : putnam_2020_b6_floor n ≤ putnam_2020_b6_floor (n + 1) :=
                    putnam_2020_b6_floor_mono (Nat.le_succ n)
                  omega
                · have hincn : putnam_2020_b6_floor (n + 1) =
                      putnam_2020_b6_floor n + 1 := by
                    have hmono : putnam_2020_b6_floor n ≤ putnam_2020_b6_floor (n + 1) :=
                      putnam_2020_b6_floor_mono (Nat.le_succ n)
                    omega
                  have heven_next : Even (putnam_2020_b6_floor (n + 1)) := by
                    rw [hincn]
                    exact Odd.add_one (by simpa [m] using hm_odd)
                  exact (Nat.not_even_iff_odd.mpr hnext heven_next).elim
              have hupper_next :
                  n + 1 ≤ Nat.floor ((((m) + 1 : ℕ) : ℝ) * putnam_2020_b6_beta) := by
                simpa [hsame_next, m] using putnam_2020_b6_self_le_upper (n + 1)
              have hrle1 :
                  n - Nat.floor ((m : ℝ) * putnam_2020_b6_beta) ≤ 1 := by
                omega
              rw [hblock', heps, htwo]
              have hrint :
                  ((n - Nat.floor ((m : ℝ) * putnam_2020_b6_beta) : ℕ) : ℤ) ≤ 1 := by
                exact_mod_cast hrle1
              linarith [ihp.1, hrint]
          · have hincm : putnam_2020_b6_floor (m + 1) =
                  putnam_2020_b6_floor m + 1 := by
              have hmono : putnam_2020_b6_floor m ≤ putnam_2020_b6_floor (m + 1) :=
                putnam_2020_b6_floor_mono (Nat.le_succ m)
              omega
            have hodd_pnext : Odd (putnam_2020_b6_floor (p + 1)) := by
              simpa [p] using putnam_2020_b6_odd_next_of_increment hm_odd hincm
            have ihp_buf := ihp.2 hodd_pnext
            have hrle3 :
                n - Nat.floor ((m : ℝ) * putnam_2020_b6_beta) ≤ 3 := by
              omega
            constructor
            · rw [hblock', heps, htwo]
              have hrint :
                  ((n - Nat.floor ((m : ℝ) * putnam_2020_b6_beta) : ℕ) : ℤ) ≤ 3 := by
                exact_mod_cast hrle3
              linarith [ihp_buf, hrint]
            · intro hnext
              have hsame_next : putnam_2020_b6_floor (n + 1) = m := by
                rcases putnam_2020_b6_floor_succ_sub_eq_zero_or_one n with hnz | hno
                · have hmono : putnam_2020_b6_floor n ≤ putnam_2020_b6_floor (n + 1) :=
                    putnam_2020_b6_floor_mono (Nat.le_succ n)
                  omega
                · have hincn : putnam_2020_b6_floor (n + 1) =
                      putnam_2020_b6_floor n + 1 := by
                    have hmono : putnam_2020_b6_floor n ≤ putnam_2020_b6_floor (n + 1) :=
                      putnam_2020_b6_floor_mono (Nat.le_succ n)
                    omega
                  have heven_next : Even (putnam_2020_b6_floor (n + 1)) := by
                    rw [hincn]
                    exact Odd.add_one (by simpa [m] using hm_odd)
                  exact (Nat.not_even_iff_odd.mpr hnext heven_next).elim
              have hupper_next :
                  n + 1 ≤ Nat.floor ((((m) + 1 : ℕ) : ℝ) * putnam_2020_b6_beta) := by
                simpa [hsame_next, m] using putnam_2020_b6_self_le_upper (n + 1)
              have hrle2 :
                  n - Nat.floor ((m : ℝ) * putnam_2020_b6_beta) ≤ 2 := by
                omega
              rw [hblock', heps, htwo]
              have hrint :
                  ((n - Nat.floor ((m : ℝ) * putnam_2020_b6_beta) : ℕ) : ℤ) ≤ 2 := by
                exact_mod_cast hrle2
              linarith [ihp_buf, hrint]

private lemma putnam_2020_b6_psum_nonneg (n : ℕ) : 0 ≤ putnam_2020_b6_psum n :=
  (putnam_2020_b6_psum_nonneg_aux n).1

private lemma putnam_2020_b6_term_eq_eps (k : ℕ) :
    ((-1 : ℝ) ^ Int.floor ((k : ℝ) * putnam_2020_b6_alpha)) =
      (putnam_2020_b6_eps (putnam_2020_b6_floor k) : ℝ) := by
  have hnon : 0 ≤ (k : ℝ) * putnam_2020_b6_alpha :=
    mul_nonneg (by positivity) putnam_2020_b6_alpha_nonneg
  have hfloor :
      Int.floor ((k : ℝ) * putnam_2020_b6_alpha) =
        (putnam_2020_b6_floor k : ℤ) := by
    rw [← Int.natCast_floor_eq_floor hnon]
  rw [hfloor]
  dsimp [putnam_2020_b6_eps]
  by_cases h : Even (putnam_2020_b6_floor k)
  · simp [h, Even.neg_one_zpow (show Even ((putnam_2020_b6_floor k : ℤ)) by
      exact_mod_cast h)]
  · have hodd : Odd ((putnam_2020_b6_floor k : ℤ)) := by
      exact Int.not_even_iff_odd.mp (by exact_mod_cast h)
    simp [h, Odd.neg_one_zpow hodd]

private lemma putnam_2020_b6_real_sum_eq_psum (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n,
        ((-1) ^ Int.floor (k * (Real.sqrt 2 - 1)) : ℝ)) =
      (putnam_2020_b6_psum n : ℝ) := by
  induction n with
  | zero =>
      simp [putnam_2020_b6_psum]
  | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      rw [ih, putnam_2020_b6_psum_succ]
      have hterm := putnam_2020_b6_term_eq_eps (n + 1)
      dsimp [putnam_2020_b6_alpha] at hterm
      rw [hterm]
      norm_num

/--
Let $n$ be a positive integer. Prove that $\sum_{k=1}^n(-1)^{\lfloor k(\sqrt{2}-1) \rfloor} \geq 0$.
-/
theorem putnam_2020_b6
(n : ℕ)
(npos : n > 0)
: ∑ k ∈ Finset.Icc 1 n, ((-1) ^ Int.floor (k * (Real.sqrt 2 - 1)) : ℝ) ≥ 0 :=
by
  have _ : n > 0 := npos
  rw [putnam_2020_b6_real_sum_eq_psum n]
  exact_mod_cast putnam_2020_b6_psum_nonneg n
