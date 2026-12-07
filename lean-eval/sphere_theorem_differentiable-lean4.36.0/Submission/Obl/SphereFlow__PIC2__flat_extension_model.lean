import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC2__flat_extension_model.Assembly
import Submission.Obl.SphereFlow__PIC2__flat_extension_model.Forward
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC2.flat_extension_model`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PIC2__flat_extension_model`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PIC2__flat_extension_model/`
belong to this obligation.
-/

theorem Submission.SphereFlow.PIC2.flat_extension_model : ∀ n : ℕ, 4 ≤ n → ∃ P : (Fin n → Fin n → Fin n → Fin n → ℝ) →L[ℝ] (Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → ℝ), (∀ R : Fin n → Fin n → Fin n → Fin n → ℝ, ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) → ((∀ i j k l, (P R) i j k l = -(P R) j i k l) ∧ (∀ i j k l, (P R) i j k l = (P R) k l i j) ∧ ∀ i j k l, (P R) i j k l + (P R) j k i l + (P R) k i j l = 0)) ∧ (∀ R : Fin n → Fin n → Fin n → Fin n → ℝ, ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) → ((∀ e : Fin 4 → Fin n → ℝ, (∀ c d, ∑ i, e c i * e d i = if c = d then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ ((∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l))) ↔ (∀ e : Fin 4 → Fin (n + 2) → ℝ, (∀ c d, ∑ i, e c i * e d i = if c = d then 1 else 0) → 0 ≤ ((∑ i, ∑ j, ∑ k, ∑ l, (P R) i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, (P R) i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + (∑ i, ∑ j, ∑ k, ∑ l, (P R) i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, (P R) i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * (∑ i, ∑ j, ∑ k, ∑ l, (P R) i j k l * e 0 i * e 1 j * e 2 k * e 3 l))))) ∧ (∀ R : Fin n → Fin n → Fin n → Fin n → ℝ, P (fun i j k l => ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q)) = (fun i j k l => ∑ p, ∑ q, ((P R) i j p q * (P R) k l p q + 2 * (P R) i p k q * (P R) j p l q - 2 * (P R) i p l q * (P R) j p k q))) ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ c d, ∑ i, e c i * e d i = if c = d then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → ∃ f : Fin 4 → Fin (n + 2) → ℝ, (∀ c d, ∑ i, f c i * f d i = if c = d then 1 else 0) ∧ ∀ R : Fin n → Fin n → Fin n → Fin n → ℝ, ((∑ i, ∑ j, ∑ k, ∑ l, (P R) i j k l * f 0 i * f 2 j * f 0 k * f 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, (P R) i j k l * f 0 i * f 3 j * f 0 k * f 3 l) + (∑ i, ∑ j, ∑ k, ∑ l, (P R) i j k l * f 1 i * f 2 j * f 1 k * f 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, (P R) i j k l * f 1 i * f 3 j * f 1 k * f 3 l) - 2 * (∑ i, ∑ j, ∑ k, ∑ l, (P R) i j k l * f 0 i * f 1 j * f 2 k * f 3 l)) = ((∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l)) := by
  intro n hn
  exact Submission.Obl.SphereFlow__PIC2__flat_extension_model.extension_model_of_arbitrary
    (fun R hR hP e =>
      Submission.Obl.SphereFlow__PIC2__flat_extension_model.arbitrary_isotropic_nonneg hn R hR hP e)
