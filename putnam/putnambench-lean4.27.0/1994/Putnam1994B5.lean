import Mathlib

open Filter Topology

private lemma putnam_1994_b5_base_nonneg {N : ℕ} (hN : 0 < N) :
    0 ≤ 1 - (1 : ℝ) / (N : ℝ) := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hle : (1 : ℝ) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast hN
  linarith

private lemma putnam_1994_b5_lower {N k : ℕ} (hN : 0 < N) :
    (1 : ℝ) - (k : ℝ) / (N : ℝ) ≤ (1 - (1 : ℝ) / (N : ℝ)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
      have hx_nonneg := putnam_1994_b5_base_nonneg (N := N) hN
      have hstep :
          (1 : ℝ) - ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤
            (1 - (k : ℝ) / (N : ℝ)) * (1 - (1 : ℝ) / (N : ℝ)) := by
        have hk_nonneg : 0 ≤ (k : ℝ) := by exact_mod_cast Nat.zero_le k
        field_simp [hNpos.ne']
        norm_num [Nat.cast_add, Nat.cast_one]
        ring_nf
        nlinarith
      calc
        (1 : ℝ) - ((k + 1 : ℕ) : ℝ) / (N : ℝ)
            ≤ (1 - (k : ℝ) / (N : ℝ)) * (1 - (1 : ℝ) / (N : ℝ)) := hstep
        _ ≤ (1 - (1 : ℝ) / (N : ℝ)) ^ k * (1 - (1 : ℝ) / (N : ℝ)) := by
            exact mul_le_mul_of_nonneg_right ih hx_nonneg
        _ = (1 - (1 : ℝ) / (N : ℝ)) ^ (k + 1) := by
            rw [pow_succ]

private lemma putnam_1994_b5_upper {N k : ℕ} (hN : 0 < N) :
    (1 - (1 : ℝ) / (N : ℝ)) ^ k ≤
      (1 : ℝ) - (k : ℝ) / (N : ℝ) +
        ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) / (2 * (N : ℝ) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
      have hx_nonneg := putnam_1994_b5_base_nonneg (N := N) hN
      have hstep :
          ((1 : ℝ) - (k : ℝ) / (N : ℝ) +
              ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) / (2 * (N : ℝ) ^ 2)) *
              (1 - (1 : ℝ) / (N : ℝ)) ≤
            (1 : ℝ) - ((k + 1 : ℕ) : ℝ) / (N : ℝ) +
              (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) - 1 : ℕ) : ℝ)) /
                (2 * (N : ℝ) ^ 2) := by
        by_cases hk0 : k = 0
        · subst k
          field_simp [hNpos.ne', two_ne_zero]
          norm_num
          ring_nf
          exact le_rfl
        · have hkpos : 1 ≤ k := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hk0)
          have hpred_cast : (((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1) := by
            simpa using (Nat.cast_sub (R := ℝ) hkpos)
          field_simp [hNpos.ne', two_ne_zero]
          norm_num [Nat.cast_add, Nat.cast_one, Nat.succ_sub_one, hpred_cast]
          ring_nf
          have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
          nlinarith [hNpos, hk_ge_one]
      calc
        (1 - (1 : ℝ) / (N : ℝ)) ^ (k + 1)
            = (1 - (1 : ℝ) / (N : ℝ)) ^ k * (1 - (1 : ℝ) / (N : ℝ)) := by
                rw [pow_succ]
        _ ≤ ((1 : ℝ) - (k : ℝ) / (N : ℝ) +
              ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) / (2 * (N : ℝ) ^ 2)) *
              (1 - (1 : ℝ) / (N : ℝ)) := by
                exact mul_le_mul_of_nonneg_right ih hx_nonneg
        _ ≤ (1 : ℝ) - ((k + 1 : ℕ) : ℝ) / (N : ℝ) +
              (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) - 1 : ℕ) : ℝ)) /
                (2 * (N : ℝ) ^ 2) := hstep

private lemma putnam_1994_b5_step_floor (N j : ℕ) (hN : 0 < N) (hj : j < N) :
    Int.floor ((1 - (1 : ℝ) / (N : ℝ)) * ((((N - j : ℕ) : ℤ) : ℝ))) =
      ((N - (j + 1) : ℕ) : ℤ) := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hjsucc : j + 1 ≤ N := Nat.succ_le_of_lt hj
  have hjle : j ≤ N := le_of_lt hj
  have hcast_target : (((N - (j + 1) : ℕ) : ℤ) : ℝ) = (N : ℝ) - ((j : ℝ) + 1) := by
    norm_num [Int.cast_natCast]
    simpa [Nat.cast_add, Nat.cast_one] using (Nat.cast_sub (R := ℝ) hjsucc)
  have hcast_m : ((((N - j : ℕ) : ℤ) : ℝ)) = (N : ℝ) - (j : ℝ) := by
    norm_num [Int.cast_natCast]
    exact Nat.cast_sub (R := ℝ) hjle
  have hmul_eq :
      (1 - (1 : ℝ) / (N : ℝ)) * ((N : ℝ) - (j : ℝ)) =
        ((N : ℝ) - (j : ℝ)) - (((N : ℝ) - (j : ℝ)) / (N : ℝ)) := by
    field_simp [hNpos.ne']
  rw [Int.floor_eq_iff]
  constructor
  · rw [hcast_target, hcast_m, hmul_eq]
    have hm_le : (N : ℝ) - (j : ℝ) ≤ (N : ℝ) := by
      have hj_nonneg : 0 ≤ (j : ℝ) := by positivity
      linarith
    have hfrac_le : ((N : ℝ) - (j : ℝ)) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]
      exact hm_le
    nlinarith
  · rw [hcast_target, hcast_m, hmul_eq]
    have hm_pos : 0 < (N : ℝ) - (j : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
    have hfrac_pos : 0 < ((N : ℝ) - (j : ℝ)) / (N : ℝ) := by positivity
    nlinarith

private lemma putnam_1994_b5_power_floor (n k : ℕ) (hn : 0 < n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Int.floor (((1 - (1 : ℝ) / ((n ^ 2 : ℕ) : ℝ)) ^ k) * ((n ^ 2 : ℕ) : ℝ)) =
      ((n ^ 2 - k : ℕ) : ℤ) := by
  let N : ℕ := n ^ 2
  have hN : 0 < N := by
    dsimp [N]
    positivity
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hkN : k ≤ N := by
    dsimp [N]
    have hn_le_sq : n ≤ n ^ 2 := by
      simpa [pow_two] using Nat.le_mul_of_pos_right n hn
    exact le_trans hkn hn_le_sq
  have hcast_sub : (((N - k : ℕ) : ℤ) : ℝ) = (N : ℝ) - (k : ℝ) := by
    norm_num [Int.cast_natCast]
    exact Nat.cast_sub (R := ℝ) hkN
  rw [show ((n ^ 2 : ℕ) : ℝ) = (N : ℝ) by rfl]
  rw [show (n ^ 2 - k : ℕ) = N - k by rfl]
  rw [Int.floor_eq_iff]
  constructor
  · rw [hcast_sub]
    have hlow := putnam_1994_b5_lower (N := N) (k := k) hN
    have hmul := mul_le_mul_of_nonneg_right hlow (le_of_lt hNpos)
    have hleft : ((1 : ℝ) - (k : ℝ) / (N : ℝ)) * (N : ℝ) = (N : ℝ) - (k : ℝ) := by
      field_simp [hNpos.ne']
    nlinarith [hleft, hmul]
  · rw [hcast_sub]
    have hup := putnam_1994_b5_upper (N := N) (k := k) hN
    have hmul := mul_le_mul_of_nonneg_right hup (le_of_lt hNpos)
    have hprod_lt : (k : ℝ) * (((k - 1 : ℕ) : ℝ)) < 2 * (N : ℝ) := by
      have hpred_cast : (((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1) := by
        simpa using (Nat.cast_sub (R := ℝ) hk1)
      dsimp [N]
      rw [hpred_cast]
      norm_num [Nat.cast_pow]
      have hkR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      nlinarith [sq_nonneg ((n : ℝ) - (k : ℝ)), sq_nonneg ((n : ℝ) - 1)]
    have hfrac_lt : ((k : ℝ) * (((k - 1 : ℕ) : ℝ))) / (2 * (N : ℝ)) < 1 := by
      have hden : 0 < 2 * (N : ℝ) := by positivity
      rw [div_lt_iff₀ hden]
      nlinarith
    have hright :
        ((1 : ℝ) - (k : ℝ) / (N : ℝ) +
          ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) / (2 * (N : ℝ) ^ 2)) * (N : ℝ) =
          (N : ℝ) - (k : ℝ) +
            ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) / (2 * (N : ℝ)) := by
      field_simp [hNpos.ne', two_ne_zero]
    nlinarith [hmul, hright, hfrac_lt]

/--
For any real number $\alpha$, define the function $f_\alpha(x)=\lfloor \alpha x \rfloor$. Let $n$ be a positive integer. Show that there exists an $\alpha$ such that for $1 \leq k \leq n$, $f_\alpha^k(n^2)=n^2-k=f_{\alpha^k}(n^2)$.
-/
theorem putnam_1994_b5
  (n : ℕ) (hn : n > 0)
  (f : ℝ → ℤ → ℤ)
  (hf : ∀ (α : ℝ) (x : ℤ), f α x = Int.floor (α * x)) :
  ∃ α : ℝ,
    ∀ k ∈ Set.Icc 1 n,
      ((f α)^[k] (n ^ 2) = n ^ 2 - k) ∧
      (f (α ^ k) (n ^ 2) = n ^ 2 - k) :=
by
  let α : ℝ := 1 - (1 : ℝ) / ((n ^ 2 : ℕ) : ℝ)
  have hN : 0 < n ^ 2 := by positivity
  have hn_le_sq : n ≤ n ^ 2 := by
    simpa [pow_two] using Nat.le_mul_of_pos_right n hn
  have hiter :
      ∀ k : ℕ, k ≤ n →
        ((f α)^[k] (((n ^ 2 : ℕ) : ℤ))) = ((n ^ 2 - k : ℕ) : ℤ) := by
    intro k hk
    induction k with
    | zero =>
        simp
    | succ k ih =>
        have hk_le_n : k ≤ n := Nat.le_of_succ_le hk
        have hk_lt_n : k < n := Nat.lt_of_succ_le hk
        have hk_lt_sq : k < n ^ 2 := lt_of_lt_of_le hk_lt_n hn_le_sq
        rw [Function.iterate_succ_apply']
        rw [ih hk_le_n]
        rw [hf]
        change
          Int.floor (α * ((((n ^ 2 - k : ℕ) : ℤ) : ℝ))) =
            ((n ^ 2 - (k + 1) : ℕ) : ℤ)
        simpa [α] using putnam_1994_b5_step_floor (n ^ 2) k hN hk_lt_sq
  refine ⟨α, ?_⟩
  intro k hk
  rcases hk with ⟨hk1, hkn⟩
  have hk_sq : k ≤ n ^ 2 := le_trans hkn hn_le_sq
  have hsub_int : ((n ^ 2 - k : ℕ) : ℤ) = (n : ℤ) ^ 2 - (k : ℤ) := by
    simpa [Nat.cast_pow] using (Nat.cast_sub (R := ℤ) hk_sq)
  constructor
  · calc
      ((f α)^[k] (n ^ 2)) = ((n ^ 2 - k : ℕ) : ℤ) := by
        simpa [Nat.cast_pow] using hiter k hkn
      _ = (n : ℤ) ^ 2 - (k : ℤ) := hsub_int
  · rw [hf]
    calc
      Int.floor ((α ^ k) * (((n : ℤ) ^ 2 : ℤ) : ℝ)) =
          ((n ^ 2 - k : ℕ) : ℤ) := by
        simpa [α, Nat.cast_pow] using putnam_1994_b5_power_floor n k hn hk1 hkn
      _ = (n : ℤ) ^ 2 - (k : ℤ) := hsub_int
