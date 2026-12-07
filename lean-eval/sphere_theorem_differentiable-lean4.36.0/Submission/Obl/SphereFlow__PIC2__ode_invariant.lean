import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC2__ode_invariant.Reduction
import Submission.Obl.SphereFlow__PIC__quadratic_null_condition
import Submission.Obl.SphereFlow__PIC2__flat_extension_model
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC2.ode_invariant`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PIC2__ode_invariant`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PIC2__ode_invariant/`
belong to this obligation.
-/

theorem Submission.SphereFlow.PIC2.ode_invariant : ∀ n : ℕ, 4 ≤ n → ∀ (R : ℝ → Fin n → Fin n → Fin n → Fin n → ℝ) (T : ℝ), (((∀ i j k l, R 0 i j k l = -R 0 j i k l) ∧ (∀ i j k l, R 0 i j k l = R 0 k l i j) ∧ ∀ i j k l, R 0 i j k l + R 0 j k i l + R 0 k i j l = 0) ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, R 0 i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R 0 i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R 0 i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R 0 i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R 0 i j k l * e 0 i * e 1 j * e 2 k * e 3 l)) → (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt R (fun i j k l => ∑ p, ∑ q, (R t i j p q * R t k l p q + 2 * R t i p k q * R t j p l q - 2 * R t i p l q * R t j p k q)) (Set.Icc 0 T) t) → ∀ t ∈ Set.Icc 0 T, ((∀ i j k l, R t i j k l = -R t j i k l) ∧ (∀ i j k l, R t i j k l = R t k l i j) ∧ ∀ i j k l, R t i j k l + R t j k i l + R t k i j l = 0) ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, R t i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R t i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R t i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R t i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R t i j k l * e 0 i * e 1 j * e 2 k * e 3 l) := by
  intro n hn R T hInitial hODE
  refine Submission.Obl.SphereFlow__PIC2__ode_invariant.pic2_ode_invariant_of_null
    ?_ R T hInitial hODE
  intro A hAlgebraic hPIC2 e he a b ha hb hZero
  obtain ⟨P, hPAlgebraic, hPIsotropic, hPQ, hLift⟩ :=
    SphereFlow.PIC2.flat_extension_model n hn
  obtain ⟨f, hf, hEvalLift⟩ := hLift e he a b ha hb
  have hNonneg := SphereFlow.PIC.quadratic_null_condition (n + 2) (by omega)
    (P A) (hPAlgebraic A hAlgebraic)
    ((hPIsotropic A hAlgebraic).mp hPIC2)
    f hf ((hEvalLift A).trans hZero)
  rw [← hPQ A, hEvalLift] at hNonneg
  exact hNonneg
