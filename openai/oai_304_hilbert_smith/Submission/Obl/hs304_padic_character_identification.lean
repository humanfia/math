import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_padic_character_identification.Evaluation
import Submission.Obl.hs304_padic_character_identification.Explicit
set_option linter.unusedVariables false

/-!
# `Submission.hs304_padic_character_identification`

Evaluation at `1` identifies continuous p-adic characters with the p-primary
subgroup of the circle. The image and injectivity are proved in `Evaluation`;
the characters furnishing surjectivity are constructed in `Explicit`.
-/

theorem Submission.hs304_padic_character_identification : ∀ (p : ℕ) [Fact p.Prime], ∃ e : PontryaginDual (Multiplicative (PadicInt p)) ≃* CommGroup.primaryComponent Circle p, ∀ χ : PontryaginDual (Multiplicative (PadicInt p)), (e χ : Circle) = χ (Multiplicative.ofAdd (1 : PadicInt p)) := by
  intro p hp
  let f := Submission.Obl.hs304_padic_character_identification.evalOnePrimary (p := p)
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨n, hn⟩ := CommGroup.mem_primaryComponent.mp z.property
    obtain ⟨χ, hχ⟩ :=
      Submission.Obl.hs304_padic_character_identification.exists_character_of_pow_eq_one
        n (z : Circle) hn
    exact ⟨χ, Subtype.ext hχ⟩
  exact ⟨MulEquiv.ofBijective f
    ⟨Submission.Obl.hs304_padic_character_identification.evalOnePrimary_injective, hf⟩,
    fun _ => rfl⟩
