import Submission.Obl.k4_profile_adapted_degree_reduction.ClearedRows

/-! The cleared Hessian is affine in the original intercept.  Pairwise
elimination therefore produces polynomial tests on the union of the groups,
before any individual group has been selected. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction
namespace ConicEngine

open MvPolynomial Submission.Lib.K4CubicTests

noncomputable section

set_option maxHeartbeats 1000000

local notation "Dd" => polynomialDirectionalDerivative

theorem directional_add_const {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (P : MvPolynomial ι ℝ) (c : ℝ) :
    Dd v (P + C c) = Dd v P := by
  simp [polynomialDirectionalDerivative]

/-- The coefficient of a constant intercept in a cleared Hessian row. -/
def interceptRow (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ) (d : Fin 3 → ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  -2 * (Dd d b)^2 + C (4*a) * Dd d (Dd d g)

theorem clearedRow_add_const (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ)
    (d : Fin 3 → ℝ) (c : ℝ) :
    clearedRow a b (g + C c) d =
      clearedRow a b g d + C c * interceptRow a b g d := by
  simp only [clearedRow, directional_add_const, interceptRow]
  rw [show C (4*a) = 2 * C (2*a) by simp only [map_mul, map_ofNat]; ring]
  ring

theorem clearedRow_sub_const (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ)
    (d : Fin 3 → ℝ) (c : ℝ) :
    clearedRow a b (g - C c) d =
      clearedRow a b g d - C c * interceptRow a b g d := by
  simpa only [map_neg, sub_eq_add_neg, neg_mul] using clearedRow_add_const a b g d (-c)

/-- The slope itself is independent of the constant intercept. -/
theorem interceptRow_add_const (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ)
    (d : Fin 3 → ℝ) (c : ℝ) :
    interceptRow a b (g + C c) d = interceptRow a b g d := by
  simp only [interceptRow, directional_add_const]

/-- Two nearly vanishing affine intercept tests give an intercept-free test. -/
theorem abs_eliminate_intercept {F₁ F₂ G₁ G₂ c ε₁ ε₂ A₁ A₂ : ℝ}
    (h₁ : |F₁ + c*G₁| ≤ ε₁) (h₂ : |F₂ + c*G₂| ≤ ε₂)
    (hG₁ : |G₁| ≤ A₁) (hG₂ : |G₂| ≤ A₂) :
    |F₁*G₂-F₂*G₁| ≤ ε₁*A₂+ε₂*A₁ := by
  have hε₁ : 0 ≤ ε₁ := (abs_nonneg _).trans h₁
  have hε₂ : 0 ≤ ε₂ := (abs_nonneg _).trans h₂
  calc
    _ = |(F₁+c*G₁)*G₂-(F₂+c*G₂)*G₁| := by congr 1; ring
    _ ≤ |(F₁+c*G₁)*G₂|+|(F₂+c*G₂)*G₁| := abs_sub _ _
    _ = |F₁+c*G₁| * |G₂|+|F₂+c*G₂| * |G₁| := by rw [abs_mul, abs_mul]
    _ ≤ ε₁*A₂+ε₂*A₁ := add_le_add
      (mul_le_mul h₁ hG₂ (abs_nonneg _) hε₁)
      (mul_le_mul h₂ hG₁ (abs_nonneg _) hε₂)

/-- A residual and its derivative bound the Wronskian without bounding the
intercept. This is the same cancellation applied along an original line. -/
theorem abs_wronskian_of_residual {F G F' G' c ε₀ ε₁ A₀ A₁ : ℝ}
    (h₀ : |F+c*G| ≤ ε₀) (h₁ : |F'+c*G'| ≤ ε₁)
    (hG₀ : |G| ≤ A₀) (hG₁ : |G'| ≤ A₁) :
    |F'*G-F*G'| ≤ ε₁*A₀+ε₀*A₁ :=
  abs_eliminate_intercept h₁ h₀ hG₁ hG₀

/-- The polynomial eliminant is unchanged if all tests use any one common
intercept, so it may be bounded pointwise with each event's own intercept. -/
theorem polynomial_intercept_eliminant
    (F₁ F₂ G₁ G₂ : MvPolynomial (Fin 3) ℝ) (c : ℝ) :
    (F₁+C c*G₁)*G₂-(F₂+C c*G₂)*G₁ = F₁*G₂-F₂*G₁ := by
  ring

end
end ConicEngine
end Submission.Obl.k4_profile_adapted_degree_reduction
