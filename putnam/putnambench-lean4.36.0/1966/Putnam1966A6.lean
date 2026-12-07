import Mathlib

open Topology Filter

private lemma putnam_1966_a6_bounds
    (a : ℕ → (ℕ → ℝ))
    (ha : ∀ n ≥ 1, a n n = n ∧
      ∀ m ≥ 1, m < n → a n m = m * Real.sqrt (1 + a n (m + 1)))
    {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (m : ℝ) * ((m : ℝ) + 2) * ((n : ℝ) - (m : ℝ) + 1) / ((n : ℝ) + 2) ≤
      a n m ∧
    a n m ≤ (m : ℝ) * ((m : ℝ) + 2) := by
  let L : ℕ → ℝ := fun j =>
    (j : ℝ) * ((j : ℝ) + 2) * ((n : ℝ) - (j : ℝ) + 1) / ((n : ℝ) + 2)
  let U : ℕ → ℝ := fun j => (j : ℝ) * ((j : ℝ) + 2)
  have hmain :
      (fun j => 1 ≤ j → L j ≤ a n j ∧ a n j ≤ U j) m := by
    refine Nat.decreasingInduction'
      (motive := fun j => 1 ≤ j → L j ≤ a n j ∧ a n j ≤ U j)
      ?step hmn ?base
    · intro k hk _ ih hk1
      have hk1_succ : 1 ≤ k + 1 := by omega
      have hnext := ih hk1_succ
      have hrec : a n k = (k : ℝ) * Real.sqrt (1 + a n (k + 1)) :=
        (ha n hn).2 k hk1 hk
      have hsqrt_upper :
          Real.sqrt (1 + a n (k + 1)) ≤ (k : ℝ) + 2 := by
        have harg :
            1 + a n (k + 1) ≤ ((k : ℝ) + 2) ^ 2 := by
          have hu := hnext.2
          dsimp [U] at hu
          norm_num [Nat.cast_add, Nat.cast_one] at hu ⊢
          nlinarith
        have h := Real.sqrt_le_sqrt harg
        have hk2_nonneg : 0 ≤ (k : ℝ) + 2 := by positivity
        simpa [Real.sqrt_sq hk2_nonneg] using h
      have hupper : a n k ≤ U k := by
        rw [hrec]
        dsimp [U]
        exact mul_le_mul_of_nonneg_left hsqrt_upper (by positivity)
      let R : ℝ := ((k : ℝ) + 2) * ((n : ℝ) - (k : ℝ) + 1) / ((n : ℝ) + 2)
      have hR_nonneg : 0 ≤ R := by
        have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt hk
        have hnum : 0 ≤ ((k : ℝ) + 2) * ((n : ℝ) - (k : ℝ) + 1) :=
          mul_nonneg (by positivity) (by linarith)
        exact div_nonneg hnum (by positivity)
      have hR_sq_to_lower : R ^ 2 ≤ 1 + L (k + 1) := by
        have hdenpos : 0 < (n : ℝ) + 2 := by positivity
        have hkltR : (k : ℝ) < n := by exact_mod_cast hk
        have hdiff :
            0 ≤
              (1 + L (k + 1)) - R ^ 2 := by
          have hfactor :
              (1 + L (k + 1)) - R ^ 2 =
                (((n : ℝ) - (k : ℝ)) * ((k : ℝ) + 2) * (((k : ℝ) + 1) ^ 2)) /
                  (((n : ℝ) + 2) ^ 2) := by
            dsimp [L, R]
            field_simp [hdenpos.ne']
            norm_num [Nat.cast_add, Nat.cast_one]
            ring
          rw [hfactor]
          have hnk_nonneg : 0 ≤ (n : ℝ) - (k : ℝ) := by linarith
          have hnum_nonneg :
              0 ≤ ((n : ℝ) - (k : ℝ)) * ((k : ℝ) + 2) * (((k : ℝ) + 1) ^ 2) :=
            mul_nonneg (mul_nonneg hnk_nonneg (by positivity)) (sq_nonneg _)
          exact div_nonneg hnum_nonneg (sq_nonneg _)
        linarith
      have hsqrt_lower : R ≤ Real.sqrt (1 + a n (k + 1)) := by
        have harg : R ^ 2 ≤ 1 + a n (k + 1) := by
          linarith [hR_sq_to_lower, hnext.1]
        have h := Real.sqrt_le_sqrt harg
        simpa [Real.sqrt_sq hR_nonneg] using h
      have hlower : L k ≤ a n k := by
        have hLk : L k = (k : ℝ) * R := by
          dsimp [L, R]
          ring
        rw [hLk, hrec]
        exact mul_le_mul_of_nonneg_left hsqrt_lower (by positivity)
      exact ⟨hlower, hupper⟩
    · intro _hn1
      have hdiag : a n n = (n : ℝ) := (ha n hn).1
      constructor
      · have hLn : L n = (n : ℝ) := by
          dsimp [L]
          field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]
          ring
        rw [hLn, hdiag]
      · rw [hdiag]
        dsimp [U]
        nlinarith [show 0 ≤ (n : ℝ) by positivity]
  simpa [L, U] using hmain hm1

/--
Prove that $$\sqrt {1 + 2 \sqrt {1 + 3 \sqrt {1 + 4 \sqrt {1 + 5 \sqrt {\dots}}}}} = 3.$$
-/
theorem putnam_1966_a6
(a : ℕ → (ℕ → ℝ))
(ha : ∀ n ≥ 1, a n n = n ∧ ∀ m ≥ 1, m < n → a n m = m * Real.sqrt (1 + a n (m + 1)))
: Tendsto (fun n => a n 1) atTop (𝓝 3) :=
by
  have hdist_bound :
      ∀ᶠ n : ℕ in atTop, dist (a n 1) 3 ≤ (6 : ℝ) / ((n + 2 : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hb := putnam_1966_a6_bounds a ha hn (m := 1) (by norm_num) hn
    have hlower : (3 : ℝ) - 6 / ((n : ℝ) + 2) ≤ a n 1 := by
      convert hb.1 using 1
      field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]
      ring
    have hupper : a n 1 ≤ (3 : ℝ) := by
      convert hb.2 using 1
      ring
    have hdist : dist (a n 1) 3 = 3 - a n 1 := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      ring
    rw [hdist]
    have hbound : 3 - a n 1 ≤ (6 : ℝ) / ((n : ℝ) + 2) := by
      linarith
    simpa [Nat.cast_add, Nat.cast_ofNat] using hbound
  have hsmall :
      Tendsto (fun n : ℕ => (6 : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_const_div_atTop_nhds_zero_nat (6 : ℝ)).comp
        (tendsto_add_atTop_nat 2)
  exact tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) hdist_bound hsmall
