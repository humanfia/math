import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC__adapted_frame_model.Frame
import Submission.Obl.SphereFlow__PIC__adapted_frame_model.Quadratic
import Submission.Obl.SphereFlow__PIC__adapted_frame_model.Transport
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC.adapted_frame_model`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PIC__adapted_frame_model`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PIC__adapted_frame_model/`
belong to this obligation.
-/

open Submission.Obl.SphereFlow__PIC__adapted_frame_model in
theorem Submission.SphereFlow.PIC.adapted_frame_model : ∀ (n : ℕ) (hn : 4 ≤ n) (R : Fin n → Fin n → Fin n → Fin n → ℝ), ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) → (∀ e : Fin 4 → Fin n → ℝ, (∀ c d, ∑ i, e c i * e d i = if c = d then 1 else 0) → 0 ≤ ((∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l))) → ∀ e : Fin 4 → Fin n → ℝ, (∀ c d, ∑ i, e c i * e d i = if c = d then 1 else 0) → ∃ S : Fin n → Fin n → Fin n → Fin n → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧ (∀ i j k l, S i j k l = S k l i j) ∧ ∀ i j k l, S i j k l + S j k i l + S k i j l = 0) ∧ (∀ e : Fin 4 → Fin n → ℝ, (∀ c d, ∑ i, e c i * e d i = if c = d then 1 else 0) → 0 ≤ ((∑ i, ∑ j, ∑ k, ∑ l, S i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, S i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + (∑ i, ∑ j, ∑ k, ∑ l, S i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, S i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * (∑ i, ∑ j, ∑ k, ∑ l, S i j k l * e 0 i * e 1 j * e 2 k * e 3 l))) ∧ (S (Fin.castLE hn 0) (Fin.castLE hn 2) (Fin.castLE hn 0) (Fin.castLE hn 2) + S (Fin.castLE hn 0) (Fin.castLE hn 3) (Fin.castLE hn 0) (Fin.castLE hn 3) + S (Fin.castLE hn 1) (Fin.castLE hn 2) (Fin.castLE hn 1) (Fin.castLE hn 2) + S (Fin.castLE hn 1) (Fin.castLE hn 3) (Fin.castLE hn 1) (Fin.castLE hn 3) - 2 * S (Fin.castLE hn 0) (Fin.castLE hn 1) (Fin.castLE hn 2) (Fin.castLE hn 3)) = ((∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l)) ∧ ((fun i j k l => ∑ p, ∑ q, (S i j p q * S k l p q + 2 * S i p k q * S j p l q - 2 * S i p l q * S j p k q)) (Fin.castLE hn 0) (Fin.castLE hn 2) (Fin.castLE hn 0) (Fin.castLE hn 2) + (fun i j k l => ∑ p, ∑ q, (S i j p q * S k l p q + 2 * S i p k q * S j p l q - 2 * S i p l q * S j p k q)) (Fin.castLE hn 0) (Fin.castLE hn 3) (Fin.castLE hn 0) (Fin.castLE hn 3) + (fun i j k l => ∑ p, ∑ q, (S i j p q * S k l p q + 2 * S i p k q * S j p l q - 2 * S i p l q * S j p k q)) (Fin.castLE hn 1) (Fin.castLE hn 2) (Fin.castLE hn 1) (Fin.castLE hn 2) + (fun i j k l => ∑ p, ∑ q, (S i j p q * S k l p q + 2 * S i p k q * S j p l q - 2 * S i p l q * S j p k q)) (Fin.castLE hn 1) (Fin.castLE hn 3) (Fin.castLE hn 1) (Fin.castLE hn 3) - 2 * (fun i j k l => ∑ p, ∑ q, (S i j p q * S k l p q + 2 * S i p k q * S j p l q - 2 * S i p l q * S j p k q)) (Fin.castLE hn 0) (Fin.castLE hn 1) (Fin.castLE hn 2) (Fin.castLE hn 3)) = ((∑ i, ∑ j, ∑ k, ∑ l, (fun i j k l => ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q)) i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, (fun i j k l => ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q)) i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + (∑ i, ∑ j, ∑ k, ∑ l, (fun i j k l => ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q)) i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, (fun i j k l => ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q)) i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * (∑ i, ∑ j, ∑ k, ∑ l, (fun i j k l => ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q)) i j k l * e 0 i * e 1 j * e 2 k * e 3 l)) := by
  intro n hn R hAlg hPIC e he
  obtain ⟨u, hue, huRows, huCols⟩ := extend_frame hn e he
  refine ⟨pull R u, pull_alg hAlg u, pull_pic hPIC u huRows, ?_, ?_⟩
  · change (pull R u (Fin.castLE hn 0) (Fin.castLE hn 2)
        (Fin.castLE hn 0) (Fin.castLE hn 2) +
      pull R u (Fin.castLE hn 0) (Fin.castLE hn 3)
        (Fin.castLE hn 0) (Fin.castLE hn 3) +
      pull R u (Fin.castLE hn 1) (Fin.castLE hn 2)
        (Fin.castLE hn 1) (Fin.castLE hn 2) +
      pull R u (Fin.castLE hn 1) (Fin.castLE hn 3)
        (Fin.castLE hn 1) (Fin.castLE hn 3) -
      2 * pull R u (Fin.castLE hn 0) (Fin.castLE hn 1)
        (Fin.castLE hn 2) (Fin.castLE hn 3)) = iso R e
    simp only [pull, hue, iso]
  · change (Q (pull R u) (Fin.castLE hn 0) (Fin.castLE hn 2)
        (Fin.castLE hn 0) (Fin.castLE hn 2) +
      Q (pull R u) (Fin.castLE hn 0) (Fin.castLE hn 3)
        (Fin.castLE hn 0) (Fin.castLE hn 3) +
      Q (pull R u) (Fin.castLE hn 1) (Fin.castLE hn 2)
        (Fin.castLE hn 1) (Fin.castLE hn 2) +
      Q (pull R u) (Fin.castLE hn 1) (Fin.castLE hn 3)
        (Fin.castLE hn 1) (Fin.castLE hn 3) -
      2 * Q (pull R u) (Fin.castLE hn 0) (Fin.castLE hn 1)
        (Fin.castLE hn 2) (Fin.castLE hn 3)) = iso (Q R) e
    rw [Q_pull R u huCols]
    simp only [pull, hue, iso]
