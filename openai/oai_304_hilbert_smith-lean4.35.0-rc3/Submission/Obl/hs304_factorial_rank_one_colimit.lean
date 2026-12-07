import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_factorial_rank_one_colimit.Factorial
import Submission.Obl.hs304_factorial_rank_one_colimit.Tensor
set_option linter.unusedVariables false

/-!
# `Submission.hs304_factorial_rank_one_colimit`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_factorial_rank_one_colimit`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_factorial_rank_one_colimit/`
belong to this obligation.
-/

theorem Submission.hs304_factorial_rank_one_colimit : ∀ (M N : Type) [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N] (a : ℕ → M →ₗ[ℤ] M) (j : ℕ → M →ₗ[ℤ] N), (∀ k : ℕ, (j (k + 1)).comp (a k) = j k) → (∀ (P : Type) [AddCommGroup P] [Module ℤ P] (g : ℕ → (M) →ₗ[ℤ] P), (∀ k : ℕ, (g (k + 1)).comp (a k) = g k) → ∃! L : (N) →ₗ[ℤ] P, ∀ k : ℕ, L.comp (j k) = g k) → ∀ e : M ≃ₗ[ℤ] ℤ, (∀ (k : ℕ) (x : M), e (a k x) = ((k + 2 : ℕ) : ℤ) * e x) → Nonempty (N ≃ₗ[ℤ] ℚ) ∧ Function.Bijective (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) (j 0)) := by
  intro M N _ _ _ _ a j hj hN e ha
  obtain ⟨E, hE⟩ :=
    Submission.Obl.hs304_factorial_rank_one_colimit.factorial_colimit_equiv a j hj hN e ha
  exact ⟨⟨E⟩,
    Submission.Obl.hs304_factorial_rank_one_colimit.tensor_map_bijective (j 0) e E hE⟩
