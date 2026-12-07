import Mathlib

abbrev putnam_1979_a3_solution : (ℝ × ℝ) → Prop :=
  fun p => ∃ m : ℤ, p.1 = m ∧ p.2 = m
-- fun (a, b) => ∃ m : ℤ, a = m ∧ b = m

private lemma putnam_1979_a3_inv_step
    (x : ℕ → ℝ)
    (hx : ∀ n : ℕ, x n ≠ 0 ∧
      (n ≥ 3 → x n = (x (n - 2)) * (x (n - 1)) /
        (2 * (x (n - 2)) - (x (n - 1)))))
    (n : ℕ) :
    (x (n + 3))⁻¹ = 2 * (x (n + 2))⁻¹ - (x (n + 1))⁻¹ := by
  have hrec0 := (hx (n + 3)).2 (by omega : n + 3 ≥ 3)
  have hrec :
      x (n + 3) =
        (x (n + 1)) * (x (n + 2)) /
          (2 * (x (n + 1)) - (x (n + 2))) := by
    simpa only [Nat.add_sub_cancel_right] using hrec0
  have hx3 : x (n + 3) ≠ 0 := (hx (n + 3)).1
  have hx1 : x (n + 1) ≠ 0 := (hx (n + 1)).1
  have hx2 : x (n + 2) ≠ 0 := (hx (n + 2)).1
  have hden : 2 * (x (n + 1)) - (x (n + 2)) ≠ 0 := by
    intro h
    have hzero : x (n + 3) = 0 := by
      rw [hrec, h]
      simp
    exact hx3 hzero
  rw [hrec]
  field_simp [hden, hx1, hx2]

private lemma putnam_1979_a3_inv_formula
    (x : ℕ → ℝ)
    (hx : ∀ n : ℕ, x n ≠ 0 ∧
      (n ≥ 3 → x n = (x (n - 2)) * (x (n - 1)) /
        (2 * (x (n - 2)) - (x (n - 1))))) :
    ∀ n : ℕ,
      (x (n + 1))⁻¹ =
        (x 1)⁻¹ + (n : ℝ) * ((x 2)⁻¹ - (x 1)⁻¹) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
      simp
  | one =>
      ring
  | more n ih0 ih1 =>
      calc
        (x (n + 3))⁻¹ =
            2 * (x (n + 2))⁻¹ - (x (n + 1))⁻¹ :=
          putnam_1979_a3_inv_step x hx n
        _ = (x 1)⁻¹ + ((n + 2 : ℕ) : ℝ) * ((x 2)⁻¹ - (x 1)⁻¹) := by
          rw [ih0, ih1]
          norm_num
          ring

private lemma putnam_1979_a3_large_of_slope_ne_zero
    (A d : ℝ) (hd : d ≠ 0) :
    ∃ N : ℕ, ∀ n : ℕ, n > N + 1 →
      1 < |A + ((n - 1 : ℕ) : ℝ) * d| := by
  have hdabs : 0 < |d| := abs_pos.mpr hd
  obtain ⟨N, hN⟩ := exists_nat_gt ((|A| + 1) / |d|)
  refine ⟨N, ?_⟩
  intro n hn
  have hNmul : |A| + 1 < (N : ℝ) * |d| := by
    have := mul_lt_mul_of_pos_right hN hdabs
    field_simp [ne_of_gt hdabs] at this
    linarith
  have hkN_nat : N ≤ n - 1 := by omega
  have hkN : (N : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hkN_nat
  have hmul_le : (N : ℝ) * |d| ≤ ((n - 1 : ℕ) : ℝ) * |d| :=
    mul_le_mul_of_nonneg_right hkN (abs_nonneg d)
  have hbigkd : |A| + 1 < |(((n - 1 : ℕ) : ℝ) * d)| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (((n - 1 : ℕ) : ℝ)))]
    exact lt_of_lt_of_le hNmul hmul_le
  have htri : |(((n - 1 : ℕ) : ℝ) * d)| ≤
      |A + ((n - 1 : ℕ) : ℝ) * d| + |A| := by
    have := abs_sub_le (A + ((n - 1 : ℕ) : ℝ) * d) 0 A
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  nlinarith

private lemma putnam_1979_a3_int_inv_abs_le_one
    (x : ℕ → ℝ) (n : ℕ) (z : ℤ)
    (hz : (z : ℝ) = x n) (hxn : x n ≠ 0) :
    |(x n)⁻¹| ≤ 1 := by
  have hz_ne : z ≠ 0 := by
    intro hzero
    have : x n = 0 := by
      rw [← hz, hzero]
      norm_num
    exact hxn this
  rw [← hz, abs_inv]
  have hzabs_int : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
  have hzabs_real : (1 : ℝ) ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hzabs_int
  exact inv_le_one_of_one_le₀ hzabs_real

/--
Let $x_1, x_2, x_3, \dots$ be a sequence of nonzero real numbers such that $$x_n = \frac{x_{n-2}x_{n-1}}{2x_{n-2}-x_{n-1}}$$ for all $n \ge 3$. For which real values of $x_1$ and $x_2$ does $x_n$ attain integer values for infinitely many $n$?
-/
theorem putnam_1979_a3
(x : ℕ → ℝ)
(hx : ∀ n : ℕ, x n ≠ 0 ∧ (n ≥ 3 → x n = (x (n - 2))*(x (n - 1))/(2*(x (n - 2)) - (x (n - 1)))))
: (∀ m : ℕ, ∃ n : ℕ, n > m ∧ ∃ a : ℤ, a = x n) ↔ putnam_1979_a3_solution (x 1, x 2) :=
by
  let A : ℝ := (x 1)⁻¹
  let d : ℝ := (x 2)⁻¹ - (x 1)⁻¹
  have hinv := putnam_1979_a3_inv_formula x hx
  have const_of_slope_zero : d = 0 → ∀ {n : ℕ}, 0 < n → x n = x 1 := by
    intro hd n hn
    have hform := hinv (n - 1)
    have hsucc : n - 1 + 1 = n := by omega
    have hd' : (x 2)⁻¹ - (x 1)⁻¹ = 0 := by
      simpa [d] using hd
    have hinveq : (x n)⁻¹ = (x 1)⁻¹ := by
      simpa [hsucc, hd'] using hform
    exact inv_inj.mp hinveq
  constructor
  · intro hInf
    have hd : d = 0 := by
      by_contra hd_ne
      obtain ⟨N, hN⟩ := putnam_1979_a3_large_of_slope_ne_zero A d hd_ne
      rcases hInf (N + 1) with ⟨n, hn, z, hz⟩
      have hform := hinv (n - 1)
      have hsucc : n - 1 + 1 = n := by omega
      have hform' : (x n)⁻¹ = A + ((n - 1 : ℕ) : ℝ) * d := by
        simpa [A, d, hsucc] using hform
      have hlarge : 1 < |(x n)⁻¹| := by
        simpa [hform'] using hN n hn
      have hsmall : |(x n)⁻¹| ≤ 1 :=
        putnam_1979_a3_int_inv_abs_le_one x n z hz (hx n).1
      linarith
    have h12 : x 1 = x 2 := by
      have hinveq : (x 2)⁻¹ = (x 1)⁻¹ := by
        have hd' : (x 2)⁻¹ - (x 1)⁻¹ = 0 := by
          simpa [d] using hd
        exact sub_eq_zero.mp hd'
      exact (inv_inj.mp hinveq).symm
    rcases hInf 0 with ⟨n, hn, z, hz⟩
    have hnpos : 0 < n := by omega
    have hxn : x n = x 1 := const_of_slope_zero hd hnpos
    refine ⟨z, ?_, ?_⟩
    · exact (hz.trans hxn).symm
    · calc
        x 2 = x 1 := h12.symm
        _ = (z : ℝ) := (hz.trans hxn).symm
  · rintro ⟨z, hz1, hz2⟩
    have h12 : x 1 = x 2 := hz1.trans hz2.symm
    have hd : d = 0 := by
      simp [d, h12]
    intro M
    refine ⟨M + 1, by omega, z, ?_⟩
    have hMpos : 0 < M + 1 := by omega
    have hxn : x (M + 1) = x 1 := const_of_slope_zero hd hMpos
    exact hz1.symm.trans hxn.symm
