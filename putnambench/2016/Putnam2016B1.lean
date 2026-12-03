import Mathlib

open Polynomial Filter Topology Real Set Nat List

noncomputable abbrev putnam_2016_b1_solution : ℝ := exp 1 - 1
-- exp 1 - 1

private lemma putnam_2016_b1_exp_sub_self_pos (t : ℝ) : 0 < exp t - t := by
  have h := Real.add_one_le_exp t
  linarith

private lemma putnam_2016_b1_one_le_exp_sub_self (t : ℝ) : 1 ≤ exp t - t := by
  have h := Real.add_one_le_exp t
  linarith

private lemma putnam_2016_b1_log_step_le_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    log (exp t - t) ≤ t ^ 2 := by
  have hpos : 0 < exp t - t := putnam_2016_b1_exp_sub_self_pos t
  have hlog : log (exp t - t) ≤ (exp t - t) - 1 :=
    Real.log_le_sub_one_of_pos hpos
  have habs : |t| ≤ 1 := abs_le.mpr ⟨by linarith, ht1⟩
  have htail : exp t - t - 1 ≤ t ^ 2 := by
    have htail_abs := Real.abs_exp_sub_one_sub_id_le habs
    have hle_abs : exp t - 1 - t ≤ |exp t - 1 - t| := le_abs_self _
    have htail' : exp t - 1 - t ≤ t ^ 2 := hle_abs.trans htail_abs
    linarith
  exact hlog.trans htail

/--
Let $x_0,x_1,x_2,\dots$ be the sequence such that $x_0=1$ and for $n \geq 0$,
\[
x_{n+1} = \ln(e^{x_n} - x_n)
\]
(as usual, the function $\ln$ is the natural logarithm). Show that the infinite series
\[
x_0 + x_1 + x_2 + \cdots
\]
converges and find its sum.
-/
theorem putnam_2016_b1
(x : ℕ → ℝ)
(hx0 : x 0 = 1)
(hxn : ∀ n : ℕ, x (n + 1) = log (exp (x n) - (x n)))
: (∑' n : ℕ, x n = putnam_2016_b1_solution) :=
by
  have hx_nonneg : ∀ n : ℕ, 0 ≤ x n := by
    intro n
    induction n with
    | zero =>
        rw [hx0]
        norm_num
    | succ n ih =>
        rw [hxn n]
        exact Real.log_nonneg (putnam_2016_b1_one_le_exp_sub_self (x n))
  have h_exp_succ : ∀ n : ℕ, exp (x (n + 1)) = exp (x n) - x n := by
    intro n
    rw [hxn n]
    exact Real.exp_log (putnam_2016_b1_exp_sub_self_pos (x n))
  have hx_diff : ∀ n : ℕ, x n = exp (x n) - exp (x (n + 1)) := by
    intro n
    have h := h_exp_succ n
    linarith
  have hx_step_le : ∀ n : ℕ, x (n + 1) ≤ x n := by
    intro n
    rw [hxn n]
    calc
      log (exp (x n) - x n) ≤ log (exp (x n)) := by
        exact Real.log_le_log (putnam_2016_b1_exp_sub_self_pos (x n)) (by linarith [hx_nonneg n])
      _ = x n := Real.log_exp (x n)
  have hx_le_one : ∀ n : ℕ, x n ≤ 1 := by
    intro n
    induction n with
    | zero =>
        rw [hx0]
    | succ n ih =>
        exact (hx_step_le n).trans ih
  have hx_sq_step : ∀ n : ℕ, x (n + 1) ≤ (x n) ^ 2 := by
    intro n
    rw [hxn n]
    exact putnam_2016_b1_log_step_le_sq (hx_nonneg n) (hx_le_one n)
  let c : ℝ := x 1
  have hc_nonneg : 0 ≤ c := hx_nonneg 1
  have hc_lt_one : c < 1 := by
    calc
      c = log (exp 1 - 1) := by
        simpa [c, hx0] using hxn 0
      _ < log (exp 1) := by
        exact Real.log_lt_log (putnam_2016_b1_exp_sub_self_pos 1) (by linarith)
      _ = 1 := Real.log_exp 1
  have hc_abs_lt_one : |c| < 1 := by
    rwa [abs_of_nonneg hc_nonneg]
  have hx_succ_le_c : ∀ n : ℕ, x (n + 1) ≤ c := by
    intro n
    induction n with
    | zero =>
        rfl
    | succ n ih =>
        exact (hx_step_le (n + 1)).trans ih
  have hx_contract : ∀ n : ℕ, x ((n + 1) + 1) ≤ c * x (n + 1) := by
    intro n
    calc
      x ((n + 1) + 1) ≤ (x (n + 1)) ^ 2 := hx_sq_step (n + 1)
      _ ≤ c * x (n + 1) := by
        have h := mul_le_mul_of_nonneg_right (hx_succ_le_c n) (hx_nonneg (n + 1))
        simpa [pow_two] using h
  have hx_bound_succ : ∀ n : ℕ, x (n + 1) ≤ c ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
        simp [c]
    | succ n ih =>
        calc
          x ((n + 1) + 1) ≤ c * x (n + 1) := hx_contract n
          _ ≤ c * c ^ (n + 1) := mul_le_mul_of_nonneg_left ih hc_nonneg
          _ = c ^ ((n + 1) + 1) := by
            rw [pow_succ]
            ring
  have hx_bound : ∀ n : ℕ, x n ≤ c ^ n := by
    intro n
    cases n with
    | zero =>
        simp [hx0]
    | succ n =>
        exact hx_bound_succ n
  have hx_tendsto_zero : Tendsto x atTop (𝓝 0) := by
    have hc_pow_tendsto : Tendsto (fun n : ℕ => c ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one hc_abs_lt_one
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc_pow_tendsto ?_ ?_
    · intro n
      exact hx_nonneg n
    · intro n
      exact hx_bound n
  have hsum_range : ∀ N : ℕ, ∑ n ∈ Finset.range N, x n = exp (x 0) - exp (x N) := by
    intro N
    induction N with
    | zero =>
        simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hdiff : x N = exp (x N) - exp (x (N + 1)) := hx_diff N
        linarith
  have hpartial_tendsto :
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, x n) atTop (𝓝 (exp 1 - 1)) := by
    have h_exp_tendsto : Tendsto (fun n : ℕ => exp (x n)) atTop (𝓝 1) := by
      simpa using Real.tendsto_exp_nhds_zero_nhds_one.comp hx_tendsto_zero
    have hsub : Tendsto (fun n : ℕ => exp 1 - exp (x n)) atTop (𝓝 (exp 1 - 1)) :=
      h_exp_tendsto.const_sub (exp 1)
    refine Filter.Tendsto.congr ?_ hsub
    intro N
    rw [hsum_range N, hx0]
  have hhasSum : HasSum x (exp 1 - 1) :=
    (hasSum_iff_tendsto_nat_of_nonneg hx_nonneg (exp 1 - 1)).2 hpartial_tendsto
  simpa [putnam_2016_b1_solution] using hhasSum.tsum_eq
