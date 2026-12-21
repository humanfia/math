import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.RealRoots
import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.CorePolynomials

/-!
# The same signed class graph in every base coordinate system

Equality of the actual hidden-variable polynomial at a base point determines all three
quadratic coefficients. Consequently every native/core base pullback gives exactly the
same global signed graph, including its clamped negative-discriminant values.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling

open MvPolynomial
open Submission.Lib.K4QuadraticSheets

noncomputable section

/-- Three ordinary hidden values determine the three actual quadratic coefficients. -/
theorem hidden_coefficients_eq_of_values (P Q : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (hQ : Q.totalDegree ≤ 2) (x y : Fin 3 → ℝ)
    (hvalue : ∀ w : ℝ, eval (Fin.snoc x w) P = eval (Fin.snoc y w) Q) :
    qg P x = qg Q y ∧ qb P x = qb Q y ∧ qc P = qc Q := by
  have h₀ := hvalue 0
  have h₁ := hvalue 1
  have hn := hvalue (-1)
  rw [eval_snoc_quadratic P hP, eval_snoc_quadratic Q hQ] at h₀ h₁ hn
  norm_num only [mul_zero, zero_pow, mul_one, mul_neg, one_pow, neg_one_sq, add_zero] at h₀ h₁ hn
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h₀, h₁, hn]

/-- Equality in the true hidden variable preserves the fixed sign-root/vertex graph. -/
theorem realRootGraph_eq_of_hidden_values (P Q : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (hQ : Q.totalDegree ≤ 2) (x y : Fin 3 → ℝ)
    (hvalue : ∀ w : ℝ, eval (Fin.snoc x w) P = eval (Fin.snoc y w) Q) (positive : Bool) :
    realRootGraph P positive x = realRootGraph Q positive y := by
  obtain ⟨hg, hb, hc⟩ := hidden_coefficients_eq_of_values P Q hP hQ x y hvalue
  simp only [realRootGraph, qdisc, hg, hb, hc]

/-- A genuine core change of BASE coordinates preserves the globally fixed class graph. -/
theorem realRootGraph_corePolynomial (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (c : Fin 3 → ℝ) (h : ℝ) (positive : Bool) (x : Fin 3 → ℝ) :
    realRootGraph (corePolynomial P c h) positive x =
      realRootGraph P positive (fun i => c i + h * x i) :=
  realRootGraph_eq_of_hidden_values _ _ ((corePolynomial_degree _ _ _).trans hP) hP _ _
    (fun w => eval_corePolynomial P c h x w) positive

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
