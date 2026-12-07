import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Seed.Mandelbar.Wake
set_option linter.unusedVariables false

/-!
# `Submission.not_joinedIn_of_noCord`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.not_joinedIn_of_noCord`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/not_joinedIn_of_noCord/`
belong to this obligation.
-/

theorem Submission.not_joinedIn_of_noCord : ∀ {M B : Set ℂ}, IsOpen B → ∀ {x y : ℂ}, x ∈ B → y ∉ closure B → (∀ c₀ ∈ frontier B ∩ M, ∀ (γ : C(unitInterval, ℂ)) (t₀ : unitInterval), (∀ t, γ t ∈ M) → γ t₀ = c₀ → t₀ < 1 → (∀ t, t₀ < t → γ t ∉ closure B) → False) → ¬ JoinedIn M x y :=
  @Submission.Seed.Mandelbar.not_joinedIn_of_noCord_unfolded
