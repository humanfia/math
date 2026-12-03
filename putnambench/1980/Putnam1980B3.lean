import Mathlib

open Filter
open scoped Topology

abbrev putnam_1980_b3_solution : Set ℝ := {a : ℝ | a ≥ 3}
-- {a : ℝ | a ≥ 3}

private lemma putnam_1980_b3_closed_form
(a : ℝ)
(u : ℕ → ℝ)
(hu : u 0 = a ∧ (∀ n : ℕ, u (n + 1) = 2 * u n - n ^ 2))
: ∀ n : ℕ, u n = (a - 3) * (2 : ℝ)^n + (n : ℝ)^2 + 2 * (n : ℝ) + 3 := by
  intro n
  induction n with
  | zero =>
      simp [hu.1]
  | succ n ih =>
      rw [hu.2 n, ih]
      norm_num [Nat.cast_add, Nat.cast_one]
      ring_nf

/--
For which real numbers $a$ does the sequence defined by the initial condition $u_0=a$ and the recursion $u_{n+1}=2u_n-n^2$ have $u_n>0$ for all $n \geq 0$? (Express the answer in the simplest form.)
-/
theorem putnam_1980_b3
(a : ℝ)
(u : ℕ → ℝ)
(hu : u 0 = a ∧ (∀ n : ℕ, u (n + 1) = 2 * u n - n ^ 2))
: (∀ n : ℕ, u n > 0) ↔ a ∈ putnam_1980_b3_solution :=
by
  have hclosed := putnam_1980_b3_closed_form a u hu
  constructor
  · intro hpos
    change (3 : ℝ) ≤ a
    by_contra hnot_ge
    let c : ℝ := 3 - a
    have hc : 0 < c := by
      dsimp [c]
      exact sub_pos.mpr (lt_of_not_ge hnot_ge)
    have htend : Tendsto (fun n : ℕ => Real.exp (Real.log 2 * (n : ℝ)) / (n : ℝ) ^ 2)
        atTop atTop := by
      simpa [Function.comp_def, mul_comm, Real.rpow_natCast] using
        (tendsto_exp_mul_div_rpow_atTop (2 : ℝ) (Real.log 2)
          (by exact Real.log_pos (by norm_num : (1 : ℝ) < 2))).comp
          tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp htend ((6 : ℝ) / c)
    let n : ℕ := N + 1
    have hnN : N ≤ n := by
      dsimp [n]
      omega
    have hn1 : 1 ≤ n := by
      dsimp [n]
      omega
    have hratio : (6 : ℝ) / c ≤ (2 : ℝ)^n / (n : ℝ)^2 := by
      have h := hN n hnN
      have hexp : Real.exp (Real.log 2 * (n : ℝ)) = (2 : ℝ)^n := by
        rw [Real.exp_mul]
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        rw [Real.rpow_natCast]
      simpa [hexp] using h
    have hmul : (6 : ℝ) * (n : ℝ)^2 ≤ c * (2 : ℝ)^n := by
      have hn2pos : 0 < (n : ℝ)^2 := by
        exact sq_pos_of_pos (Nat.cast_pos.mpr hn1)
      field_simp [hc.ne', hn2pos.ne'] at hratio ⊢
      nlinarith
    have hpoly : (n : ℝ)^2 + 2 * (n : ℝ) + 3 ≤ 6 * (n : ℝ)^2 := by
      have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hunonpos : u n ≤ 0 := by
      rw [hclosed n]
      rw [show a - 3 = -(3 - a) by ring]
      dsimp [c] at hmul
      nlinarith
    exact (not_lt_of_ge hunonpos) (hpos n)
  · intro ha n
    have ha_ge : (3 : ℝ) ≤ a := by
      simpa [putnam_1980_b3_solution] using ha
    rw [hclosed n]
    have hcoef : 0 ≤ a - 3 := sub_nonneg.mpr ha_ge
    have hpow : 0 ≤ (2 : ℝ)^n := pow_nonneg (by norm_num) n
    have hprod : 0 ≤ (a - 3) * (2 : ℝ)^n := mul_nonneg hcoef hpow
    have hsq : 0 ≤ (n : ℝ)^2 := sq_nonneg _
    have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
