import Mathlib

open Topology Filter
open scoped BigOperators

private lemma putnam_1966_a3_bounds
    (x : ℕ → ℝ)
    (hx1 : 0 < x 1 ∧ x 1 < 1)
    (hxi : ∀ n ≥ 1, x (n + 1) = (x n) * (1 - (x n))) :
    ∀ n ≥ 1, 0 < x n ∧ x n < 1 := by
  intro n hn
  refine Nat.le_induction ?base ?step n hn
  · exact hx1
  · intro n hn hxn
    have hrec := hxi n hn
    have htail_pos : 0 < 1 - x n := sub_pos.mpr hxn.2
    have htail_lt_one : 1 - x n < 1 := by linarith [hxn.1]
    constructor
    · rw [hrec]
      exact mul_pos hxn.1 htail_pos
    · rw [hrec]
      calc
        x n * (1 - x n) < x n * 1 :=
          mul_lt_mul_of_pos_left htail_lt_one hxn.1
        _ = x n := by ring
        _ < 1 := hxn.2

private lemma putnam_1966_a3_recip_succ
    (x : ℕ → ℝ)
    (hx1 : 0 < x 1 ∧ x 1 < 1)
    (hxi : ∀ n ≥ 1, x (n + 1) = (x n) * (1 - (x n)))
    {n : ℕ} (hn : 1 ≤ n) :
    (x (n + 1))⁻¹ = (x n)⁻¹ + (1 - x n)⁻¹ := by
  have hx_bounds := putnam_1966_a3_bounds x hx1 hxi n hn
  have hx_ne : x n ≠ 0 := ne_of_gt hx_bounds.1
  have htail_ne : 1 - x n ≠ 0 := ne_of_gt (sub_pos.mpr hx_bounds.2)
  rw [hxi n hn]
  field_simp [hx_ne, htail_ne]
  ring

private lemma putnam_1966_a3_recip_lower
    (x : ℕ → ℝ)
    (hx1 : 0 < x 1 ∧ x 1 < 1)
    (hxi : ∀ n ≥ 1, x (n + 1) = (x n) * (1 - (x n))) :
    ∀ n : ℕ, (n : ℝ) ≤ (x (n + 1))⁻¹ := by
  intro n
  induction n with
  | zero =>
      simpa using inv_nonneg.mpr hx1.1.le
  | succ n ih =>
      have hx_bounds := putnam_1966_a3_bounds x hx1 hxi (n + 1) (by omega)
      have hrecip := putnam_1966_a3_recip_succ x hx1 hxi (n := n + 1) (by omega)
      have hterm : (1 : ℝ) ≤ (1 - x (n + 1))⁻¹ := by
        exact (one_le_inv₀ (sub_pos.mpr hx_bounds.2)).2 (by linarith [hx_bounds.1])
      calc
        ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
        _ ≤ (x (n + 1))⁻¹ + (1 - x (n + 1))⁻¹ := by linarith
        _ = (x (n + 2))⁻¹ := hrecip.symm

private lemma putnam_1966_a3_recip_telescope
    (x : ℕ → ℝ)
    (hx1 : 0 < x 1 ∧ x 1 < 1)
    (hxi : ∀ n ≥ 1, x (n + 1) = (x n) * (1 - (x n))) :
    ∀ n : ℕ,
      (x (n + 1))⁻¹ =
        (x 1)⁻¹ + ∑ i ∈ Finset.range n, (1 - x (i + 1))⁻¹ := by
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hrecip := putnam_1966_a3_recip_succ x hx1 hxi (n := n + 1) (by omega)
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      exact hrecip

/--
If $0 < x_1 < 1$ and $x_{n+1} = x_n(1 - x_n)$ for all $n \ge 1$, prove that $\lim_{n \to \infty} nx_n = 1$.
-/
theorem putnam_1966_a3
(x : ℕ → ℝ)
(hx1 : 0 < x 1 ∧ x 1 < 1)
(hxi : ∀ n ≥ 1, x (n + 1) = (x n) * (1 - (x n)))
: Tendsto (fun n : ℕ => n * (x n)) atTop (𝓝 1) :=
by
  have hy_shift_atTop : Tendsto (fun n : ℕ => (x (n + 1))⁻¹) atTop atTop := by
    refine tendsto_atTop_mono (fun n => putnam_1966_a3_recip_lower x hx1 hxi n) ?_
    exact tendsto_natCast_atTop_atTop
  have hy_atTop : Tendsto (fun n : ℕ => (x n)⁻¹) atTop atTop := by
    exact (tendsto_add_atTop_iff_nat 1).mp hy_shift_atTop
  have hx_to_zero : Tendsto (fun n : ℕ => x n) atTop (𝓝 0) := by
    have h := hy_atTop.inv_tendsto_atTop
    have h' :
        Tendsto (fun n : ℕ => ((fun n : ℕ => (x n)⁻¹)⁻¹) n) atTop (𝓝 (0 : ℝ)) := h
    simpa [Pi.inv_apply, inv_inv] using h'
  have hx_shift_to_zero : Tendsto (fun n : ℕ => x (n + 1)) atTop (𝓝 0) :=
    hx_to_zero.comp (tendsto_add_atTop_nat 1)
  have hu :
      Tendsto (fun n : ℕ => (1 - x (n + 1))⁻¹) atTop (𝓝 1) := by
    simpa using
      (tendsto_const_nhds.sub hx_shift_to_zero).inv₀
        (by norm_num : (1 - (0 : ℝ)) ≠ 0)
  have hcesaro :
      Tendsto
        (fun n : ℕ => (n : ℝ)⁻¹ *
          ∑ i ∈ Finset.range n, (1 - x (i + 1))⁻¹) atTop (𝓝 1) := by
    simpa [one_div] using hu.cesaro
  have hconst :
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (x 1)⁻¹) atTop (𝓝 0) := by
    have hn_inv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using
        (tendsto_one_div_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0))
    simpa using hn_inv.mul tendsto_const_nhds
  have hy_over_n :
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (x (n + 1))⁻¹) atTop (𝓝 1) := by
    have hsum :
        Tendsto
          (fun n : ℕ =>
            (n : ℝ)⁻¹ * (x 1)⁻¹ +
              (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (1 - x (i + 1))⁻¹)
          atTop (𝓝 1) := by
      simpa using hconst.add hcesaro
    refine hsum.congr (fun n => ?_)
    rw [putnam_1966_a3_recip_telescope x hx1 hxi n, mul_add]
  have hn_mul_shift :
      Tendsto (fun n : ℕ => (n : ℝ) * x (n + 1)) atTop (𝓝 1) := by
    have h := hy_over_n.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hsucc_mul_shift :
      Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * x (n + 1)) atTop (𝓝 1) := by
    have hsum :
        Tendsto (fun n : ℕ => (n : ℝ) * x (n + 1) + x (n + 1)) atTop (𝓝 1) := by
      simpa using hn_mul_shift.add hx_shift_to_zero
    simpa [Nat.cast_add, Nat.cast_one, left_distrib, add_mul, mul_add, mul_comm, mul_left_comm,
      mul_assoc] using hsum
  exact (tendsto_add_atTop_iff_nat 1).mp (by
    simpa using hsucc_mul_shift)
