/-
Adapted from: here:o139
Uniform order-before-constant tail absorption, developed by x0595.
-/

import Mathlib

namespace Submission.Lib.BR3RootAlignment

theorem exists_root_tail_order {δ A : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ C : ℝ, 0 < C → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        C / (ε ^ (-δ)) ^ (2 * (N + 1)) ≤ ε ^ A / 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (A / (2 * δ))
  have hN' := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp hN
  let p := δ * (2 * (N + 1) : ℕ) - A
  have hp : 0 < p := by dsimp [p]; push_cast; nlinarith
  refine ⟨N, ?_⟩
  intro C hC
  refine ⟨Real.exp (-(Real.log (2 * C) / p)), Real.exp_pos _, ?_⟩
  intro ε hε hεsmall
  have hlog := Real.log_lt_log hε hεsmall
  rw [Real.log_exp] at hlog
  have hcost : Real.log (2 * C) / p < -Real.log ε := by linarith
  have hcost' := (div_lt_iff₀ hp).mp hcost
  have hbase := Real.rpow_pos_of_pos hε (-δ)
  apply (Real.log_le_log_iff (div_pos hC (pow_pos hbase _))
    (div_pos (Real.rpow_pos_of_pos hε A) (by norm_num))).mp
  rw [Real.log_div hC.ne' (pow_ne_zero _ hbase.ne'), Real.log_pow,
    Real.log_rpow hε,
    Real.log_div (Real.rpow_pos_of_pos hε A).ne' (by norm_num), Real.log_rpow hε]
  rw [Real.log_mul (by norm_num) hC.ne'] at hcost'
  dsimp [p] at hcost'
  push_cast at hcost' ⊢
  nlinarith

/-- A polynomial population count is absorbed after fixing the decay
order, and before every population and every current coefficient law. -/
theorem exists_polynomial_tail_order {δ A H K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) :
    ∃ N : ℕ, ∀ C : ℝ, 0 ≤ C → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < min ε₀ 1 → ∀ n : ℕ,
        (n : ℝ) ≤ K * ε ^ (-2 * H) →
        (C / (ε ^ (-δ)) ^ (N + 3)) ^ 2 * n ≤ ε ^ A / 4 := by
  obtain ⟨N, hN⟩ := exists_root_tail_order (A := A + 2 * H) hδ
  refine ⟨N, ?_⟩
  intro C hC
  obtain ⟨ε₀, hε₀, htail⟩ := hN (2 * C ^ 2 * K + 1) (by positivity)
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hsmall n hcount
  let T := ε ^ (-δ)
  have hT : 1 ≤ T := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    hε (hsmall.trans_le (min_le_right _ _)).le (by linarith)
  have hsmall' := htail ε hε (hsmall.trans_le (min_le_left _ _))
  have hden : T ^ (2 * (N + 1)) ≤ T ^ (2 * (N + 3)) :=
    pow_le_pow_right₀ hT (by omega)
  have hdiv : C ^ 2 / T ^ (2 * (N + 3)) ≤ C ^ 2 / T ^ (2 * (N + 1)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
  have hconst : C ^ 2 * K / T ^ (2 * (N + 1)) ≤ ε ^ (A + 2 * H) / 4 := by
    have hh := (div_le_iff₀ (by positivity : 0 < T ^ (2 * (N + 1)))).mp hsmall'
    apply (div_le_iff₀ (by positivity : 0 < T ^ (2 * (N + 1)))).mpr
    nlinarith
  have heq : (C / T ^ (N + 3)) ^ 2 = C ^ 2 / T ^ (2 * (N + 3)) := by
    rw [div_pow, ← pow_mul]
    congr 2
    omega
  rw [heq]
  calc
    _ ≤ (C ^ 2 / T ^ (2 * (N + 3))) * (K * ε ^ (-2 * H)) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ ≤ (C ^ 2 / T ^ (2 * (N + 1))) * (K * ε ^ (-2 * H)) :=
      mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = (C ^ 2 * K / T ^ (2 * (N + 1))) * ε ^ (-2 * H) := by ring
    _ ≤ (ε ^ (A + 2 * H) / 4) * ε ^ (-2 * H) :=
      mul_le_mul_of_nonneg_right hconst (Real.rpow_pos_of_pos hε _).le
    _ = ε ^ A / 4 := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hε]
      congr 2
      ring

/-- Uniform candidate truncation for a linear pairing with an all-order
entry tail and a polynomial source count. The fixed floor is relative to
the original total energy, so arbitrary retained subclasses share the
same precision. No numerical truncation budget is supplied. -/
theorem exists_uniform_polynomial_truncation {δ A H K : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) :
    ∃ N : ℕ, ∀ C : ℝ, 0 ≤ C → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < min ε₀ 1 → ∀ (n : ℕ) (E : ℝ) (a b : ℂ),
        0 ≤ E → (n : ℝ) ≤ K * ε ^ (-2 * H) →
        ‖a - b‖ ≤ (C / (ε ^ (-δ)) ^ (N + 3)) * Real.sqrt ((n : ℝ) * E) →
        ε ^ A * E ≤ ‖a‖ ^ 2 → ‖a‖ ^ 2 ≤ 4 * ‖b‖ ^ 2 := by
  obtain ⟨N, hN⟩ := exists_polynomial_tail_order (A := A) (H := H) hδ hK
  refine ⟨N, ?_⟩
  intro C hC
  obtain ⟨ε₀, hε₀, htail⟩ := hN C hC
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hsmall n E a b hE hcount herr hfloor
  have hbudget := htail ε hε hsmall n hcount
  have herrsq : ‖a - b‖ ^ 2 ≤ ‖a‖ ^ 2 / 4 := by
    calc
      _ ≤ ((C / (ε ^ (-δ)) ^ (N + 3)) * Real.sqrt ((n : ℝ) * E)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) herr 2
      _ = (C / (ε ^ (-δ)) ^ (N + 3)) ^ 2 * ((n : ℝ) * E) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ = ((C / (ε ^ (-δ)) ^ (N + 3)) ^ 2 * n) * E := by ring
      _ ≤ (ε ^ A / 4) * E := mul_le_mul_of_nonneg_right hbudget hE
      _ ≤ _ := by linarith
  have htriangle := norm_add_le b (a - b)
  rw [add_sub_cancel] at htriangle
  nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a - b),
    sq_nonneg (‖b‖ - ‖a - b‖)]

end Submission.Lib.BR3RootAlignment
