import Mathlib

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open Filter

/-- One uniform threshold pays for group, coefficient and subbin deletion,
and for restoring the original reciprocal-subpower mass. -/
theorem uniform_group_power_budget {ε η τ ζ lam : ℝ}
    (h₁ : 2 * ζ < τ) (h₂ : 2 * ζ < η)
    (h₃ : 2 * ζ + η + ε / 10 < lam) (hε : ζ < ε) :
    ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      2 * N ^ (2 * ζ - τ) + N ^ (2 * ζ - η) +
        4 * N ^ (2 * ζ + η + ε / 10 - lam) ≤ 1 / 2 ∧
      2 * N ^ ζ ≤ N ^ ε := by
  let β := min (τ - 2 * ζ) (min (η - 2 * ζ) (lam - 2 * ζ - η - ε / 10))
  have hβ : 0 < β := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hb₁ : β ≤ τ - 2 * ζ := min_le_left _ _
  have hb₂ : β ≤ η - 2 * ζ := (min_le_right _ _).trans (min_le_left _ _)
  have hb₃ : β ≤ lam - 2 * ζ - η - ε / 10 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hevent : ∀ᶠ N : ℝ in atTop, 2 ≤ N ∧ 14 ≤ N ^ β ∧ 2 ≤ N ^ (ε - ζ) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      (tendsto_rpow_atTop hβ).eventually (eventually_ge_atTop (14 : ℝ)),
      (tendsto_rpow_atTop (by linarith : 0 < ε - ζ)).eventually
        (eventually_ge_atTop (2 : ℝ))] with N hN hβN hεN
    exact ⟨hN, hβN, hεN⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp hevent
  refine ⟨max 2 M, le_max_left _ _, ?_⟩
  intro N hN
  obtain ⟨hN2, hβN, hεN⟩ := hM N ((le_max_right _ _).trans hN)
  have hN1 : 1 ≤ N := by linarith
  have hNpos : 0 < N := by linarith
  have hpow (u v : ℝ) (huv : u ≤ v) : N ^ u ≤ N ^ v :=
    Real.rpow_le_rpow_of_exponent_le hN1 huv
  have hsmall : 7 * N ^ (-β) ≤ 1 / 2 := by
    have hh := mul_le_mul_of_nonneg_right hβN (Real.rpow_nonneg hNpos.le (-β))
    have heq : N ^ β * N ^ (-β) = 1 := by rw [← Real.rpow_add hNpos]; simp
    rw [heq] at hh
    linarith
  constructor
  · calc
      _ ≤ 2 * N ^ (-β) + N ^ (-β) + 4 * N ^ (-β) := by
        gcongr
        · linarith only [hb₁]
        · linarith only [hb₂]
        · linarith only [hb₃]
      _ = 7 * N ^ (-β) := by ring
      _ ≤ _ := hsmall
  · have hh := mul_le_mul_of_nonneg_right hεN (Real.rpow_nonneg hNpos.le ζ)
    have heq : N ^ (ε - ζ) * N ^ ζ = N ^ ε := by
      rw [← Real.rpow_add hNpos]
      congr 1
      ring
    rwa [heq] at hh

end Submission.Obl.k4_critical_derivative_evaluation_lists
