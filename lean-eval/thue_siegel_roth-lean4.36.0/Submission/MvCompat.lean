import Mathlib.Algebra.MvPolynomial.Basic

/-! Applied forms of `MvPolynomial` coefficient lemmas (restoring the pre-refactor statements). -/

namespace MvPolynomial

variable {R σ : Type*} [CommSemiring R]

theorem coeff_add_apply (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    (p + q).coeff m = p.coeff m + q.coeff m := by simp

theorem coeff_zero_apply (m : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff m = 0 := by simp

end MvPolynomial
