import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.Compactness
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC2.shifted_pinching_remainder`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PIC2__shifted_pinching_remainder/`
belong to this obligation.
-/

theorem Submission.SphereFlow.PIC2.shifted_pinching_remainder : ∀ n : ℕ, 4 ≤ n → (fun (alg : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (round : (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (pinched : ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => ∀ ε δ h : ℝ, 0 < ε → ε < δ → δ < 1 → 0 ≤ h → Bornology.IsBounded {R : (Fin n → Fin n → Fin n → Fin n → ℝ) | alg R ∧ pinched δ (R + h • round) ∧ ¬pinched ε R}) (fun ε R => ∀ u v w z : Fin n → ℝ, ∑ i, u i * u i = 1 → ∑ i, v i * v i = 1 → ∑ i, u i * v i = 0 → ∑ i, w i * w i = 1 → ∑ i, z i * z i = 1 → ∑ i, w i * z i = 0 → ε * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * w i * z j * w k * z l) ≤ (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * u i * v j * u k * v l))) (fun i j k l => (if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0))) (fun R => (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) := by
  intro n hn
  simpa only [Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.Algebraic,
    Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.Pinched,
    Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.dot_apply,
    Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.form_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.round] using
    (Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.shifted_remainder_bounded n)
