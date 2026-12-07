import Mathlib

open Matrix Filter Topology Set Nat

/--
Let $(x_n)$ be a sequence, and let $y_n = x_{n-1} + 2*x_n$ for $n \geq 2$. Suppose that $(y_n)$ converges, then prove that $(x_n)$ converges.
-/
theorem putnam_1969_a6
(x : ℕ → ℝ)
(y : ℕ → ℝ)
(hy1 : ∀ n ≥ 2, y n = x (n-1) + 2 * (x n))
(hy2 : ∃ c : ℝ, Tendsto y atTop (𝓝 c))
: ∃ C : ℝ, Tendsto x atTop (𝓝 C) :=
by
  rcases hy2 with ⟨c, hyc⟩
  refine ⟨c / 3, ?_⟩
  let z : ℕ → ℝ := fun n => x n - c / 3
  have hrec : ∀ n : ℕ, 2 ≤ n → z n = (y n - c) / 2 - z (n - 1) / 2 := by
    intro n hn
    dsimp [z]
    rw [hy1 n hn]
    ring
  have hineq : ∀ n : ℕ, 2 ≤ n → |z n| ≤ |y n - c| / 2 + |z (n - 1)| / 2 := by
    intro n hn
    rw [hrec n hn]
    calc
      |(y n - c) / 2 - z (n - 1) / 2| ≤ |(y n - c) / 2| + |z (n - 1) / 2| := by
        exact abs_sub ((y n - c) / 2) (z (n - 1) / 2)
      _ = |y n - c| / 2 + |z (n - 1)| / 2 := by
        simp [abs_div]
  have hy0 : Tendsto (fun n => y n - c) atTop (𝓝 0) := by
    simpa using hyc.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c))
  have hz : Tendsto z atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    rcases (Metric.tendsto_atTop.mp hy0) (ε / 2) hε2 with ⟨Ny, hyNy⟩
    let M : ℕ := max Ny 2
    have hM_y : ∀ n ≥ M, |y n - c| < ε / 2 := by
      intro n hn
      have := hyNy n ((le_max_left Ny 2).trans hn)
      simpa [Real.dist_eq] using this
    have hM2 : 2 ≤ M := le_max_right Ny 2
    have hpow_tendsto : Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k) * |z M|) atTop (𝓝 0) := by
      have hbase : |(1 / 2 : ℝ)| < 1 := by norm_num
      simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hbase).mul_const |z M|
    rcases (Metric.tendsto_atTop.mp hpow_tendsto) (ε / 2) hε2 with ⟨K, hK⟩
    have hKsmall : ((1 / 2 : ℝ) ^ K) * |z M| < ε / 2 := by
      have := hK K le_rfl
      have hnonneg : 0 ≤ ((1 / 2 : ℝ) ^ K) * |z M| := by positivity
      simpa [Real.dist_eq, abs_of_nonneg hnonneg] using this
    have hbound : ∀ k : ℕ, |z (M + k)| ≤ ε / 2 + ((1 / 2 : ℝ) ^ k) * |z M| := by
      intro k
      induction k with
      | zero =>
          simp
          nlinarith [hε2, abs_nonneg (z M)]
      | succ k ih =>
          have hn2 : 2 ≤ M + (k + 1) := hM2.trans (Nat.le_add_right M (k + 1))
          have hprev : (M + (k + 1) - 1) = M + k := by omega
          have hs := hineq (M + (k + 1)) hn2
          rw [hprev] at hs
          have hydiv : |y (M + (k + 1)) - c| / 2 ≤ (ε / 2) / 2 := by
            exact div_le_div_of_nonneg_right (le_of_lt (hM_y (M + (k + 1)) (Nat.le_add_right M (k + 1)))) (by norm_num : (0 : ℝ) ≤ 2)
          have hzdiv : |z (M + k)| / 2 ≤ (ε / 2 + (1 / 2 : ℝ) ^ k * |z M|) / 2 := by
            exact div_le_div_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 2)
          calc
            |z (M + (k + 1))| ≤ |y (M + (k + 1)) - c| / 2 + |z (M + k)| / 2 := hs
            _ ≤ (ε / 2) / 2 + (ε / 2 + (1 / 2 : ℝ) ^ k * |z M|) / 2 := add_le_add hydiv hzdiv
            _ = ε / 2 + (1 / 2 : ℝ) ^ (k + 1) * |z M| := by
              rw [pow_succ]
              ring
    have hNKsmall : |z (M + K)| < ε := by
      have := hbound K
      nlinarith
    have htail : ∀ j : ℕ, |z (M + K + j)| < ε := by
      intro j
      induction j with
      | zero =>
          simpa [Nat.add_assoc] using hNKsmall
      | succ j ih =>
          have hnM : M ≤ M + K + (j + 1) := by omega
          have hn2 : 2 ≤ M + K + (j + 1) := hM2.trans hnM
          have hprev : (M + K + (j + 1) - 1) = M + K + j := by omega
          have hs := hineq (M + K + (j + 1)) hn2
          rw [hprev] at hs
          have hylt := hM_y (M + K + (j + 1)) hnM
          nlinarith
    refine ⟨M + K, ?_⟩
    intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := htail j
    simpa [Real.dist_eq, Nat.add_assoc] using this
  simpa [z] using hz.add_const (c / 3)
