import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.jordan_biholomorph_uniform_continuity.Trap
set_option linter.unusedVariables false

/-!
# `Submission.jordan_biholomorph_uniform_continuity`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.jordan_biholomorph_uniform_continuity`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/jordan_biholomorph_uniform_continuity/`
belong to this obligation.
-/

theorem Submission.jordan_biholomorph_uniform_continuity : ∀ (U V : Set ℂ), IsOpen U → IsConnected U → Bornology.IsBounded U → (∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ Set.range γ = frontier U) → IsOpen V → IsConnected V → Bornology.IsBounded V → (∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ Set.range γ = frontier V) → ∀ e : OpenPartialHomeomorph ℂ ℂ, U ⊆ e.source → AnalyticOnNhd ℂ (fun w : ℂ => e w) e.source → AnalyticOnNhd ℂ (fun w : ℂ => e.symm w) e.target → (fun w : ℂ => e w) '' U = V → UniformContinuousOn (fun w : ℂ => e w) U := by
  intro U V hU hUc hUb hJU hV hVc hVb hJV e hUs he _ hUV
  exact Submission.Obl.jordan_biholomorph_uniform_continuity.jordan_uniformContinuousOn
    hU hUc hUb hJU hV hVc hVb hJV e hUs he hUV
