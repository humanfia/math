import Mathlib

open Set Function Filter Topology

/--
Let $a_n$ be a strictly monotonic increasing sequence of positive integers. Let $b_n$ be the least common multiple of $a_1, a_2, \dots , a_n$. Prove that $\sum_{n=1}^{\infty} 1/b_n$ converges.
-/
theorem putnam_1964_b5
(a b : ℕ → ℕ)
(ha : StrictMono a ∧ ∀ n : ℕ, a n > 0)
(hb : b 0 = a 0 ∧ ∀ n : ℕ, b (n + 1) = lcm (b n) (a (n + 1)))
: (∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (1 : ℝ) / b n) atTop (𝓝 L)) :=
by
  have ha_strict : StrictMono a := ha.1
  have ha_pos : ∀ n : ℕ, 0 < a n := ha.2
  have ha_lower : ∀ n : ℕ, n + 1 ≤ a n := by
    intro n
    induction n with
    | zero =>
        exact ha_pos 0
    | succ n ih =>
        have hlt : a n < a (n + 1) := ha_strict (Nat.lt_succ_self n)
        omega
  have hdvd : ∀ {i n : ℕ}, i ≤ n → a i ∣ b n := by
    intro i n hin
    induction n generalizing i with
    | zero =>
        have hi : i = 0 := Nat.eq_zero_of_le_zero hin
        subst i
        rw [hb.1]
    | succ n ih =>
        by_cases hi : i = n + 1
        · subst i
          rw [hb.2]
          exact Nat.dvd_lcm_right (b n) (a (n + 1))
        · have hin' : i ≤ n := by omega
          have hdiv : a i ∣ b n := ih hin'
          rw [hb.2]
          exact Nat.dvd_trans hdiv (Nat.dvd_lcm_left (b n) (a (n + 1)))
  have hb_pos : ∀ n : ℕ, 0 < b n := by
    intro n
    induction n with
    | zero =>
        rw [hb.1]
        exact ha_pos 0
    | succ n ih =>
        rw [hb.2]
        exact Nat.lcm_pos ih (ha_pos (n + 1))
  have hquot_lower : ∀ n m : ℕ, m ≤ n → n + 1 - m ≤ b n / a m := by
    intro n m hm
    refine Nat.decreasingInduction
      (motive := fun m hm => n + 1 - m ≤ b n / a m) ?_ ?_ hm
    · intro k hk ih
      have hk_le : k ≤ n := Nat.le_of_lt hk
      have hks_le : k + 1 ≤ n := Nat.succ_le_of_lt hk
      have hlt_a : a k < a (k + 1) := ha_strict (Nat.lt_succ_self k)
      have hlt_q : b n / a (k + 1) < b n / a k := by
        rw [Nat.div_lt_div_left (Nat.ne_of_gt (hb_pos n)) (hdvd hks_le) (hdvd hk_le)]
        exact hlt_a
      omega
    · have hdiv : a n ∣ b n := hdvd (le_refl n)
      have hle : a n ≤ b n := Nat.le_of_dvd (hb_pos n) hdiv
      have hpos : 0 < b n / a n := Nat.div_pos hle (ha_pos n)
      omega
  have hquad : ∀ n : ℕ, (n / 2 + 1) * (n + 1 - n / 2) ≤ b n := by
    intro n
    let m := n / 2
    have hm : m ≤ n := Nat.div_le_self n 2
    have hq : n + 1 - m ≤ b n / a m := hquot_lower n m hm
    have hal : m + 1 ≤ a m := ha_lower m
    have hmul : (b n / a m) * a m = b n := Nat.div_mul_cancel (hdvd hm)
    have hprod : (n + 1 - m) * (m + 1) ≤ (b n / a m) * a m :=
      Nat.mul_le_mul hq hal
    simpa [m, Nat.mul_comm, hmul] using hprod
  have hfloor :
      ∀ n : ℕ,
        (((n : ℝ) + 1) ^ 2 : ℝ) ≤
          4 * (((n / 2 + 1) * (n + 1 - n / 2) : ℕ) : ℝ) := by
    intro n
    rcases Nat.even_or_odd n with hn | hn
    · rcases hn with ⟨k, rfl⟩
      have hdiv : (k + k) / 2 = k := by omega
      have hsub : k + k + 1 - k = k + 1 := by omega
      rw [hdiv, hsub]
      norm_num
      nlinarith [sq_nonneg (k : ℝ)]
    · rcases hn with ⟨k, rfl⟩
      have hdiv : (2 * k + 1) / 2 = k := by omega
      have hsub : 2 * k + 1 + 1 - k = k + 2 := by omega
      rw [hdiv, hsub]
      norm_num
      nlinarith [sq_nonneg (k : ℝ)]
  have hsquare :
      ∀ n : ℕ, (((n : ℝ) + 1) ^ 2 : ℝ) ≤ 4 * (b n : ℝ) := by
    intro n
    have hquad_real :
        (((n / 2 + 1) * (n + 1 - n / 2) : ℕ) : ℝ) ≤ (b n : ℝ) := by
      exact_mod_cast hquad n
    nlinarith [hfloor n]
  have hcomp :
      Summable (fun n : ℕ => 4 * (1 / (((n : ℝ) + 1) ^ 2))) := by
    have hs :
        Summable (fun n : ℕ => 1 / ((n : ℝ) ^ (2 : ℝ))) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    have hs_nat :
        Summable (fun n : ℕ => 1 / ((n : ℝ) ^ (2 : ℕ))) := by
      simp at hs ⊢
    have hs_shift :
        Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))) :=
      (summable_nat_add_iff (G := ℝ) 1).2 hs_nat
    simpa [Nat.cast_add, Nat.cast_one, add_comm, add_left_comm, add_assoc]
      using hs_shift.mul_left 4
  have hbound :
      ∀ n : ℕ, ‖(1 : ℝ) / b n‖ ≤ 4 * (1 / (((n : ℝ) + 1) ^ 2)) := by
    intro n
    have hb_real : 0 < (b n : ℝ) := by exact_mod_cast hb_pos n
    have hn_real : 0 < (((n : ℝ) + 1) ^ 2 : ℝ) := by positivity
    have hle : (1 : ℝ) / b n ≤ 4 / (((n : ℝ) + 1) ^ 2) := by
      rw [div_le_div_iff₀ hb_real hn_real]
      nlinarith [hsquare n]
    have hnonneg : 0 ≤ (1 : ℝ) / b n := by positivity
    simpa [Real.norm_of_nonneg hnonneg, div_eq_mul_inv] using hle
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / b n) :=
    Summable.of_norm_bounded hcomp hbound
  exact ⟨_, hsum.hasSum.tendsto_sum_nat⟩
