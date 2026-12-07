import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__Rounding__rescaled_pinching_limits.Rigidity
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.Rounding.rescaled_pinching_limits`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__Rounding__rescaled_pinching_limits`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__Rounding__rescaled_pinching_limits/`
belong to this obligation.
-/

theorem Submission.SphereFlow.Rounding.rescaled_pinching_limits : ∀ n : ℕ, 2 ≤ n → ∀ F : Set (Fin n → Fin n → Fin n → Fin n → ℝ), (∀ ε : ℝ, 0 < ε → ε < 1 → Bornology.IsBounded {R | R ∈ F ∧ ¬∀ u v w z : Fin n → ℝ, ∑ i, u i * u i = 1 → ∑ i, v i * v i = 1 → ∑ i, u i * v i = 0 → ∑ i, w i * w i = 1 → ∑ i, z i * z i = 1 → ∑ i, w i * z i = 0 → ε * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * w i * z j * w k * z l) ≤ (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * u i * v j * u k * v l)}) → (∀ (R : ℕ → Fin n → Fin n → Fin n → Fin n → ℝ) (a : ℕ → ℝ) (S : Fin n → Fin n → Fin n → Fin n → ℝ), (∀ m : ℕ, R m ∈ F) → (∀ m : ℕ, 0 ≤ a m) → Filter.Tendsto a Filter.atTop (nhds (0 : ℝ)) → Filter.Tendsto (fun m i j k l => a m * R m i j k l) Filter.atTop (nhds S) → ((∀ i j k l, S i j k l = -S j i k l) ∧ (∀ i j k l, S i j k l = S k l i j) ∧ ∀ i j k l, S i j k l + S j k i l + S k i j l = 0) → ∃ κ : ℝ, 0 ≤ κ ∧ ∀ i j k l, S i j k l = κ * ((if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0))) := by
  intro n hn F hF R a S hR ha ha0 hS halg
  have hbounded : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Bornology.IsBounded {T | T ∈ F ∧
        ¬Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.Pinched ε T} := by
    simpa only [Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.Pinched,
      Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.dot_apply,
      Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.form_apply] using hF
  have hpinched : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.Pinched ε S := by
    intro ε hε0 hε1
    exact Submission.Obl.SphereFlow__Rounding__rescaled_pinching_limits.pinched_rescaling_limit
      (hbounded ε hε0 hε1) R a S hR ha ha0 hS
  obtain ⟨κ, hκ, heq⟩ :=
    Submission.Obl.SphereFlow__Rounding__rescaled_pinching_limits.round_of_all_pinched hn halg hpinched
  refine ⟨κ, hκ, ?_⟩
  intro i j k l
  exact congrFun (congrFun (congrFun (congrFun heq i) j) k) l
