-- Adapted from LOT tree oai_074 obligation o062 (k4_scalar_mesh_projection), session x0212,
-- branch x0212 at commit 82cea2e4, file Submission/Obl/k4_scalar_mesh_projection/LongWitnessCoefficients.lean;
-- only the namespace was renamed into o230's.
import Submission.Obl.k4_scalar_grid_cartesian_field.Cart.CoefficientBounds
import Submission.Lib.K4PolynomialRemez

namespace Submission.Obl.k4_scalar_grid_cartesian_field.Cart

open Set MeasureTheory

/-- Each polynomial's own original long witness row controls its
coefficients. Different polynomials need not share witness times. -/
theorem exists_long_witness_coefficient_constant (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
      ∀ (S : Set ℝ) (g : ℝ → ℝ) (η H ρ : ℝ),
      0 < η → η ≤ 1 → 0 ≤ H → 0 ≤ ρ → S ⊆ Icc (0 : ℝ) 1 →
      ENNReal.ofReal η ≤ volume S →
      (∀ t ∈ S, |g t| ≤ H) → (∀ t ∈ S, |g t-p.eval t| ≤ ρ) →
      ∀ k : ℕ, |p.coeff k| ≤ C*(8*((D : ℝ)+1)/η)^D*(H+ρ) := by
  obtain ⟨C,hC,hcoeff⟩ := Switching.exists_univariate_coefficient_constant D
  refine ⟨C,hC,?_⟩
  intro p hp S g η H ρ hη hη1 hH hρ hS hmass hG hfit
  have hbound (t : ℝ) (ht : t ∈ S) : |p.eval t| ≤ H+ρ := by
    have htri := abs_add_le (p.eval t-g t) (g t)
    rw [sub_add_cancel] at htri
    have hfit' : |p.eval t-g t| ≤ ρ := by simpa only [abs_sub_comm] using hfit t ht
    linarith [hG t ht]
  have hnorm := Submission.Lib.K4PolynomialRemez.polynomial_remez_unit p D hp S
    hη hη1 (add_nonneg hH hρ) hS hmass hbound
  intro k
  have hfactor : 0 ≤ (8*((D : ℝ)+1)/η)^D*(H+ρ) := by positivity
  exact (hcoeff p hp _ hfactor hnorm k).trans_eq (by ring)

end Submission.Obl.k4_scalar_grid_cartesian_field.Cart
