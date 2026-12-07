import Submission.Port.RealIrreducible
import Submission.Seed.Mandelbar.Basic

/-!
# The holomorphic second iterate `F_c = f_c ∘ f_c`

`f_c(z) = z̄² + c` is antiholomorphic; `F_c = f_c ∘ f_c` is the monic quartic polynomial
`(z² + c̄)² + c`. Even iterates of `f_c` are iterates of `F_c`, and odd iterates are
`f_c ∘ F_c^n`. This is the bridge from the antiholomorphic family to the polynomial tools of
Mathlib (`Polynomial.isCoveringMapOn_eval`, Gauss–Lucas, ...) and of the ported
`mandelbrot_connected` library (`Submission.Seed.MandelbrotConnected.Lemniscate`,
`...EquipotentialCover`), which are stated for arbitrary complex polynomials.
-/

open Function Polynomial
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Seed.Mandelbar

/-- The second iterate `F_c(z) = (z² + c̄)² + c` as a polynomial. -/
noncomputable def secondIterate (c : ℂ) : ℂ[X] := (X ^ 2 + C (conj c)) ^ 2 + C c

theorem eval_secondIterate (c z : ℂ) :
    (secondIterate c).eval z = Tantibar c (Tantibar c z) := by
  simp [secondIterate, tantibar_two]

theorem iterate_two_eq (c : ℂ) : (Tantibar c)^[2] = fun z => (secondIterate c).eval z := by
  funext z
  simp [eval_secondIterate]

/-- Even iterates of `f_c` are iterates of the holomorphic quartic `F_c`. -/
theorem iterate_two_mul (c : ℂ) (n : ℕ) :
    (Tantibar c)^[2 * n] = (fun z => (secondIterate c).eval z)^[n] := by
  rw [Function.iterate_mul, iterate_two_eq]

/-- Odd iterates: `f_c^{2n+1} = f_c ∘ F_c^n`. -/
theorem iterate_two_mul_add_one (c : ℂ) (n : ℕ) (z : ℂ) :
    (Tantibar c)^[2 * n + 1] z = Tantibar c ((fun z => (secondIterate c).eval z)^[n] z) := by
  rw [Function.iterate_succ_apply', iterate_two_mul]

theorem secondIterate_eq_comp (c : ℂ) :
    secondIterate c = (X ^ 2 + C c).comp (X ^ 2 + C (conj c)) := by
  simp [secondIterate]

theorem natDegree_sq_add_C (a : ℂ) : (X ^ 2 + C a : ℂ[X]).natDegree = 2 := by
  rw [natDegree_add_C, natDegree_X_pow]

theorem monic_sq_add_C (a : ℂ) : (X ^ 2 + C a : ℂ[X]).Monic :=
  monic_X_pow_add_C a two_ne_zero

theorem natDegree_secondIterate (c : ℂ) : (secondIterate c).natDegree = 4 := by
  rw [secondIterate_eq_comp, natDegree_comp, natDegree_sq_add_C, natDegree_sq_add_C]

theorem monic_secondIterate (c : ℂ) : (secondIterate c).Monic := by
  rw [secondIterate_eq_comp]
  exact (monic_sq_add_C c).comp (monic_sq_add_C _) (by rw [natDegree_sq_add_C]; norm_num)

/-- `F_c'(z) = 4 z (z² + c̄)`: the critical points of `F_c` are `0` and `±√(-c̄)`. -/
theorem derivative_secondIterate (c : ℂ) :
    derivative (secondIterate c) = C 4 * X * (X ^ 2 + C (conj c)) := by
  simp only [secondIterate, derivative_add, derivative_C, add_zero, derivative_pow,
    derivative_X]
  simp only [map_ofNat, Nat.cast_ofNat]
  ring_nf

theorem conj_eval_secondIterate (c z : ℂ) :
    conj ((secondIterate c).eval z) = (secondIterate (conj c)).eval (conj z) := by
  simp [secondIterate, map_add, map_pow]

/-- The critical orbit at even times is the `F_c`-orbit of `0`. -/
theorem orbit_two_mul (c : ℂ) (n : ℕ) :
    orbit c (2 * n) = (fun z => (secondIterate c).eval z)^[n] 0 := by
  simp only [orbit]
  rw [iterate_two_mul]

end Submission.Seed.Mandelbar
