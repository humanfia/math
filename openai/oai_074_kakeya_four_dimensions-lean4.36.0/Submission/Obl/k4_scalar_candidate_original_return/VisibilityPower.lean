import Submission.Obl.k4_scalar_candidate_original_return.VisibilityRemez

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return

open MeasureTheory Set MvPolynomial

/-- The fixed quadratic Remez constant and a polynomial sublevel-area floor
cost only a fixed multiple of the relative exponent. -/
theorem quadratic_sublevel_power_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N σ β : ℝ, 1 ≤ N → 0 < σ → 0 ≤ β → C ≤ N ^ σ →
      ∀ (P : MvPolynomial (Fin 2) ℝ), P.totalDegree ≤ 2 →
        ∀ S : Set (Fin 2 → ℝ), S ⊆ Icc (0 : Fin 2 → ℝ) 1 →
          ENNReal.ofReal (N ^ (-β * σ)) ≤ volume S →
          (∀ z ∈ S, |eval z P| ≤ N ^ σ) →
          ∀ d, |P.coeff d| ≤ N ^ ((4 * β + 2) * σ) := by
  obtain ⟨C, hC, hbound⟩ := quadratic_sublevel_coefficient_bound
  refine ⟨C, hC, ?_⟩
  intro N σ β hN hσ hβ hCN P hP S hS hmass hsmall d
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hη : 0 < N ^ (-β * σ) := Real.rpow_pos_of_pos hN0 _
  have hη1 : N ^ (-β * σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN (by nlinarith only [hβ, hσ])
  have hcoef := hbound P hP S _ _ hη hη1
    (Real.rpow_pos_of_pos hN0 σ).le hS hmass hsmall d
  have hpower : ((N ^ (-β * σ)) ^ (4 : ℕ))⁻¹ = N ^ (4 * β * σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_neg hN0.le]
    congr 1
    ring
  calc
    _ ≤ C * ((N ^ (-β * σ)) ^ (4 : ℕ))⁻¹ * N ^ σ := hcoef
    _ = C * N ^ (4 * β * σ) * N ^ σ := by rw [hpower]
    _ ≤ N ^ σ * N ^ (4 * β * σ) * N ^ σ := by gcongr
    _ = _ := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring

end Submission.Obl.k4_scalar_candidate_original_return
