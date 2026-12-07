import Mathlib

namespace Submission.Obl.br3_finite_synthesis_moment_of_positive_transport

open Finset

/-- The finite Cauchy--Schwarz estimate used after counting a cell's actual
source and target populations. -/
theorem matrix_cell_bound {n m : ℕ} (A : Fin m → Fin n → ℂ) (co : Fin n → ℂ)
    {K : ℝ} (hK : 0 ≤ K) (hA : ∀ i j, ‖A i j‖ ≤ K) :
    (∑ i, ‖∑ j, co j * A i j‖ ^ 2) ≤
      (m : ℝ) * n * K ^ 2 * ∑ j, ‖co j‖ ^ 2 := by
  have hrow (i : Fin m) : ‖∑ j, co j * A i j‖ ^ 2 ≤
      (n : ℝ) * K ^ 2 * ∑ j, ‖co j‖ ^ 2 := by
    have hnorm : ‖∑ j, co j * A i j‖ ≤ ∑ j, ‖co j‖ * ‖A i j‖ := by
      simpa only [norm_mul] using norm_sum_le univ (fun j => co j * A i j)
    have hcs := sum_mul_sq_le_sq_mul_sq univ (fun j => ‖co j‖) (fun j => ‖A i j‖)
    have hent : (∑ j, ‖A i j‖ ^ 2) ≤ (n : ℝ) * K ^ 2 := by
      calc
        _ ≤ ∑ _j : Fin n, K ^ 2 := sum_le_sum fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hA i j) 2
        _ = _ := by simp
    calc
      _ ≤ (∑ j, ‖co j‖ * ‖A i j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ (∑ j, ‖co j‖ ^ 2) * ∑ j, ‖A i j‖ ^ 2 := hcs
      _ ≤ (∑ j, ‖co j‖ ^ 2) * ((n : ℝ) * K ^ 2) :=
        mul_le_mul_of_nonneg_left hent (sum_nonneg fun j _ => sq_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∑ _i : Fin m, (n : ℝ) * K ^ 2 * ∑ j, ‖co j‖ ^ 2 := sum_le_sum fun i _ => hrow i
    _ = _ := by simp [mul_assoc]

end Submission.Obl.br3_finite_synthesis_moment_of_positive_transport
