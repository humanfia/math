import Mathlib

namespace Submission.Obl.br3_regular_rounded_affine_bit_capture

/-- Linear spatial and boundary errors can be absorbed with the quantifier order
required by the capture statement: first sigma, then m, then the depth. -/
theorem exists_uniform_budget {β e C : ℝ} (hβ : 0 < β) (he : 0 < e)
    (hC : 0 ≤ C) (A : ℕ → ℝ) (D : ℕ → ℕ → ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∀ r : ℕ, 0 < r → ∃ m₀ : ℕ,
      ∀ m : ℕ, 0 < m → m₀ ≤ m → ∃ l₀ : ℕ, 0 < l₀ ∧
        ∀ σ : ℝ, 0 < σ → σ ≤ τ → ∀ l : ℕ, l₀ ≤ l →
          C * σ * (m * l) + A r * l + D r m + β * r * l ≤ β * e * (m * l) := by
  have hbe : 0 < β * e := mul_pos hβ he
  have hC1 : 0 < 4 * (C + 1) := by positivity
  refine ⟨min (1 / 2) (β * e / (4 * (C + 1))),
    lt_min (by norm_num) (div_pos hbe hC1),
    (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro r hr
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (|A r| + β * r) / (β * e))
  refine ⟨N, ?_⟩
  intro m hm hNm
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hNmR : (N : ℝ) ≤ m := by exact_mod_cast hNm
  have hcoef : 4 * (A r + β * r) ≤ β * e * m := by
    have h := (div_lt_iff₀ hbe).mp hN
    have hmul := mul_le_mul_of_nonneg_left hNmR hbe.le
    have habs := le_abs_self (A r)
    nlinarith
  obtain ⟨L, hL⟩ := exists_nat_gt (4 * |D r m| / (β * e * m))
  refine ⟨L + 1, by omega, ?_⟩
  intro σ hσ hστ l hl
  have hlR : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hLlR : (L : ℝ) ≤ l := by exact_mod_cast (show L ≤ l by omega)
  have hD : 4 * D r m ≤ β * e * m * l := by
    have h := (div_lt_iff₀ (mul_pos hbe hmR)).mp hL
    have hmul := mul_le_mul_of_nonneg_left hLlR (mul_pos hbe hmR).le
    have habs := le_abs_self (D r m)
    nlinarith
  have hσ' : σ ≤ β * e / (4 * (C + 1)) := hστ.trans (min_le_right _ _)
  have hσbudget : 4 * (C * σ) ≤ β * e := by
    have h := (le_div_iff₀ hC1).mp hσ'
    nlinarith
  have hσmul := mul_le_mul_of_nonneg_right hσbudget (mul_nonneg hmR.le hlR)
  have hcoefmul := mul_le_mul_of_nonneg_right hcoef hlR
  have htotal := mul_nonneg hbe.le (mul_nonneg hmR.le hlR)
  nlinarith

end Submission.Obl.br3_regular_rounded_affine_bit_capture
