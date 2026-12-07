import Mathlib

-- fun (a, b) => ∃ m : ℤ, a = m ∧ b = m
/--
Let $x_1, x_2, x_3, \dots$ be a sequence of nonzero real numbers such that $$x_n = \frac{x_{n-2}x_{n-1}}{2x_{n-2}-x_{n-1}}$$ for all $n \ge 3$. For which real values of $x_1$ and $x_2$ does $x_n$ attain integer values for infinitely many $n$?
-/
theorem putnam_1979_a3
(x : ℕ → ℝ)
(hx : ∀ n : ℕ, x n ≠ 0 ∧ (n ≥ 3 → x n = (x (n - 2))*(x (n - 1))/(2*(x (n - 2)) - (x (n - 1)))))
: (∀ m : ℕ, ∃ n : ℕ, n > m ∧ ∃ a : ℤ, a = x n) ↔ ((fun (a, b) => ∃ m : ℤ, a = m ∧ b = m) : (ℝ × ℝ) → Prop ) (x 1, x 2) := by
  let y : ℕ → ℝ := fun n => (x n)⁻¹
  have hyrec : ∀ n : ℕ, n ≥ 3 → y n = 2 * y (n - 1) - y (n - 2) := by
    intro n hn
    have hnz : x n ≠ 0 := (hx n).1
    have hprev2 : x (n - 2) ≠ 0 := (hx (n - 2)).1
    have hprev1 : x (n - 1) ≠ 0 := (hx (n - 1)).1
    have hxn : x n = x (n - 2) * x (n - 1) / (2 * x (n - 2) - x (n - 1)) := (hx n).2 hn
    have hden : 2 * x (n - 2) - x (n - 1) ≠ 0 := by
      intro h
      have hxzero : x n = 0 := by
        rw [hxn, h]
        simp
      exact hnz hxzero
    dsimp [y]
    rw [hxn]
    field_simp [hprev2, hprev1, hden]
  let d : ℝ := y 2 - y 1
  have hyform : ∀ k : ℕ, y (k + 1) = y 1 + (k : ℝ) * d := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp [d]
    | one =>
        dsimp [d]
        ring
    | more k hk hk1 =>
        have hrec := hyrec (k + 3) (by omega)
        have hrec' : y (k + 3) = 2 * y (k + 2) - y (k + 1) := by
          simpa using hrec
        rw [show (k + 2) + 1 = k + 3 by omega]
        rw [hrec', show k + 2 = k + 1 + 1 by omega, hk1, hk]
        norm_num [Nat.cast_add]
        ring
  constructor
  · intro hinf
    have hd : d = 0 := by
      by_contra hdne
      have habsd_pos : 0 < |d| := abs_pos.mpr hdne
      obtain ⟨K, hK⟩ := exists_nat_gt ((|y 1| + 1) / |d|)
      have hKmul : |y 1| + 1 < (K : ℝ) * |d| := by
        have hmul := mul_lt_mul_of_pos_right hK habsd_pos
        have hne : |d| ≠ 0 := ne_of_gt habsd_pos
        calc
          |y 1| + 1 = ((|y 1| + 1) / |d|) * |d| := by field_simp [hne]
          _ < (K : ℝ) * |d| := by simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
      obtain ⟨n, hn, z, hz⟩ := hinf (K + 1)
      have hkge : K ≤ n - 1 := by omega
      have hy_n : y n = y 1 + ((n - 1 : ℕ) : ℝ) * d := by
        have hform := hyform (n - 1)
        rw [show (n - 1) + 1 = n by omega] at hform
        exact hform
      have hprod_ge : (K : ℝ) * |d| ≤ ((n - 1 : ℕ) : ℝ) * |d| := by
        have hkge_real : (K : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hkge
        exact mul_le_mul_of_nonneg_right hkge_real (abs_nonneg d)
      have hybig : 1 < |y n| := by
        have hbigprod : |y 1| + 1 < ((n - 1 : ℕ) : ℝ) * |d| := lt_of_lt_of_le hKmul hprod_ge
        have hkabs : |(((n - 1 : ℕ) : ℝ) * d)| = ((n - 1 : ℕ) : ℝ) * |d| := by
          rw [abs_mul, abs_of_nonneg]
          positivity
        have hbigabs : |y 1| + 1 < |(((n - 1 : ℕ) : ℝ) * d)| := by
          simpa [hkabs] using hbigprod
        have hrev : |(((n - 1 : ℕ) : ℝ) * d)| - |y 1| ≤ |y n| := by
          have h := abs_sub_abs_le_abs_sub (((n - 1 : ℕ) : ℝ) * d) (-(y 1))
          simpa [hy_n, abs_neg, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
        have hone : 1 < |(((n - 1 : ℕ) : ℝ) * d)| - |y 1| := by
          linarith
        exact lt_of_lt_of_le hone hrev
      have hxsmall : |x n| < 1 := by
        have hxabs_pos : 0 < |x n| := abs_pos.mpr (hx n).1
        have hybig' : 1 < |(x n)⁻¹| := by simpa [y] using hybig
        have hybig'' : 1 < (|x n|)⁻¹ := by simpa [abs_inv] using hybig'
        exact (one_lt_inv₀ hxabs_pos).mp hybig''
      have hz_ne : z ≠ 0 := by
        intro hz0
        have hxzero : x n = 0 := by
          rw [← hz, hz0]
          norm_num
        exact (hx n).1 hxzero
      have hx_abs_ge : (1 : ℝ) ≤ |x n| := by
        have hz_abs_ge : (1 : ℝ) ≤ |(z : ℝ)| := by
          exact_mod_cast Int.one_le_abs hz_ne
        simpa [hz] using hz_abs_ge
      linarith
    obtain ⟨n, hnpos, z, hz⟩ := hinf 0
    have hy_n1 : y n = y 1 := by
      have hform := hyform (n - 1)
      rw [show (n - 1) + 1 = n by omega] at hform
      simpa [hd] using hform
    have hx_n1 : x n = x 1 := inv_inj.mp hy_n1
    have hx12 : x 1 = x 2 := by
      have hy12 : y 2 = y 1 := by
        have hform := hyform 1
        simpa [hd] using hform
      exact (inv_inj.mp hy12).symm
    refine ⟨z, ?_, ?_⟩
    · rw [← hx_n1]
      exact hz.symm
    · rw [← hx12, ← hx_n1]
      exact hz.symm
  · intro hsol
    rcases hsol with ⟨z, hx1z, hx2z⟩
    have hd : d = 0 := by
      dsimp [d, y]
      rw [hx1z, hx2z]
      ring
    intro M
    refine ⟨M + 1, by omega, z, ?_⟩
    have hy_M : y (M + 1) = y 1 := by
      have hform := hyform M
      simpa [hd] using hform
    have hx_M : x (M + 1) = x 1 := inv_inj.mp hy_M
    rw [hx_M]
    exact hx1z.symm
