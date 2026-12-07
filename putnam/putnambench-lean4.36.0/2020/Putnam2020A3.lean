import Mathlib

open Filter Topology

abbrev putnam_2020_a3_solution : Prop := False
-- False

lemma putnam_2020_a3_sin_inv_sq_step {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 / (Real.sin x) ^ 2 ≤ 1 / x ^ 2 + 1 := by
  have hs_lower : x ^ 2 / (1 + x ^ 2) ≤ (Real.sin x) ^ 2 := by
    have hsin : x - x ^ 3 / 4 < Real.sin x := by
      have h6 := Real.sin_gt_sub_cube hx0
      have h3 := pow_pos hx0 3
      linarith
    have haux_pos : 0 < x - x ^ 3 / 4 := by
      nlinarith [sq_nonneg x, sq_nonneg (x - 1)]
    have hpoly : x ^ 2 / (1 + x ^ 2) ≤ (x - x ^ 3 / 4) ^ 2 := by
      have hden : 0 < 1 + x ^ 2 := by positivity
      rw [div_le_iff₀ hden]
      have hx2le : x ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg x, sq_nonneg (x - 1)]
      have hx4nonneg : 0 ≤ x ^ 4 := pow_nonneg hx0.le 4
      have hfactor : 0 ≤ x ^ 4 - 7 * x ^ 2 + 8 := by
        nlinarith
      have hprod : 0 ≤ x ^ 4 * (x ^ 4 - 7 * x ^ 2 + 8) / 16 := by positivity
      have hident :
          (x - x ^ 3 / 4) ^ 2 * (1 + x ^ 2) - x ^ 2 =
            x ^ 4 * (x ^ 4 - 7 * x ^ 2 + 8) / 16 := by
        ring
      nlinarith
    exact hpoly.trans (pow_le_pow_left₀ haux_pos.le hsin.le 2)
  have hx2pos : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hdenpos : 0 < 1 + x ^ 2 := by positivity
  calc
    1 / (Real.sin x) ^ 2 ≤ 1 / (x ^ 2 / (1 + x ^ 2)) :=
      one_div_le_one_div_of_le (div_pos hx2pos hdenpos) hs_lower
    _ = 1 / x ^ 2 + 1 := by
      field_simp [hx2pos.ne']

lemma putnam_2020_a3_sum_range_shift_eq_Icc (a : ℕ → ℝ) :
    ∀ m : ℕ,
      (∑ n ∈ Finset.range m, (a (n + 1)) ^ 2) =
        ∑ n ∈ Finset.Icc 1 m, (a n) ^ 2
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, putnam_2020_a3_sum_range_shift_eq_Icc a m]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]

lemma putnam_2020_a3_shifted_square_lower
    (a : ℕ → ℝ)
    (ha0 : a 0 = Real.pi / 2)
    (ha : ∀ n, a (n + 1) = Real.sin (a n)) :
    ∀ n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ≤ (a (n + 1)) ^ 2 := by
  have hpi_one : (1 : ℝ) < Real.pi := by
    nlinarith [Real.pi_gt_three]
  have hpos_le : ∀ n : ℕ, 0 < a (n + 1) ∧ a (n + 1) ≤ 1 := by
    intro n
    induction n with
    | zero =>
        have ha1 : a 1 = 1 := by
          simpa [ha0, Real.sin_pi_div_two] using ha 0
        constructor <;> nlinarith
    | succ n ih =>
        have hlt_pi : a (n + 1) < Real.pi := lt_of_le_of_lt ih.2 hpi_one
        have hpos : 0 < a (n + 2) := by
          simpa [Nat.succ_eq_add_one, ha (n + 1)] using
            Real.sin_pos_of_pos_of_lt_pi ih.1 hlt_pi
        have hle_self : a (n + 2) ≤ a (n + 1) := by
          simpa [Nat.succ_eq_add_one, ha (n + 1)] using Real.sin_le ih.1.le
        exact ⟨hpos, hle_self.trans ih.2⟩
  have hinv_bound : ∀ n : ℕ, 1 / (a (n + 1)) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero =>
        have ha1 : a 1 = 1 := by
          simpa [ha0, Real.sin_pi_div_two] using ha 0
        simp [ha1]
    | succ n ih =>
        have hstep :=
          putnam_2020_a3_sin_inv_sq_step (hpos_le n).1 (hpos_le n).2
        calc
          1 / (a (n + 2)) ^ 2 =
              1 / (Real.sin (a (n + 1))) ^ 2 := by
                rw [ha (n + 1)]
          _ ≤ 1 / (a (n + 1)) ^ 2 + 1 := hstep
          _ ≤ ((n + 1 : ℕ) : ℝ) + 1 := by nlinarith [ih]
          _ = ((n + 2 : ℕ) : ℝ) := by norm_cast
  intro n
  have ha_sq_pos : 0 < (a (n + 1)) ^ 2 := sq_pos_of_pos (hpos_le n).1
  have h_inv_pos : 0 < 1 / (a (n + 1)) ^ 2 := by positivity
  calc
    1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (1 / (a (n + 1)) ^ 2) :=
      one_div_le_one_div_of_le h_inv_pos (hinv_bound n)
    _ = (a (n + 1)) ^ 2 := by
      field_simp [ha_sq_pos.ne']

lemma putnam_2020_a3_not_summable_shifted_harmonic :
    ¬ Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) := by
  intro hs
  exact Real.not_summable_one_div_natCast <|
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).1 (by
      simpa using hs)

/--
Let $a_0 = \pi/2$, and let $a_n = \sin(a_{n-1})$ for $n \geq 1$. Determine whether
\[
\sum_{n=1}^\infty a_n^2
\]
converges.
-/
theorem putnam_2020_a3
  (a : ℕ → ℝ)
  (ha0 : a 0 = Real.pi / 2)
  (ha : ∀ n, a (n+1) = Real.sin (a n)) :
  (∃ L, Tendsto (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, (a n)^2) atTop (𝓝 L)) ↔ putnam_2020_a3_solution := by
  constructor
  · rintro ⟨L, hL⟩
    have hnonneg : ∀ n : ℕ, 0 ≤ (a (n + 1)) ^ 2 := fun _ => sq_nonneg _
    have hsum_range :
        Tendsto (fun m : ℕ => ∑ n ∈ Finset.range m, (a (n + 1)) ^ 2) atTop (𝓝 L) := by
      simpa [putnam_2020_a3_sum_range_shift_eq_Icc] using hL
    have hsummable_a : Summable (fun n : ℕ => (a (n + 1)) ^ 2) :=
      ((hasSum_iff_tendsto_nat_of_nonneg hnonneg L).2 hsum_range).summable
    have hsummable_harmonic : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) :=
      Summable.of_nonneg_of_le
        (fun n : ℕ => by positivity)
        (putnam_2020_a3_shifted_square_lower a ha0 ha)
        hsummable_a
    exact putnam_2020_a3_not_summable_shifted_harmonic hsummable_harmonic
  · intro h
    exact False.elim h
