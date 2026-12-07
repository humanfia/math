import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.wake_marked_germ_geometry
import Submission.Obl.marked_germ_common_polynomial
import Submission.Obl.equal_degree_semiconjugacy_rigidity

/-!
The geometric child converts an exterior cord into a marked parabolic germ.
Continuation gives equal-degree polynomial semiconjugacies, and rigidity
contradicts the nonsymmetric parameter chosen by the geometric child.
-/

theorem Submission.exists_wake : ∃ B : Set ℂ, IsOpen B ∧ Complex.mk (-5883 / 5000) (447 / 2500) ∈ B ∧ (0 : ℂ) ∉ closure B ∧ ∀ c₀ ∈ frontier B ∩ LeanEval.ComplexAnalysis.Mandelbar, ∀ (γ : C(unitInterval, ℂ)) (t₀ : unitInterval), (∀ t, γ t ∈ LeanEval.ComplexAnalysis.Mandelbar) → γ t₀ = c₀ → t₀ < 1 → (∀ t, t₀ < t → γ t ∉ closure B) → False := by
  obtain ⟨B, c, z, hB, hx, hzero, hnonreal, hinfinite, hperiod, hexact,
    hmultiplier, hsimple, hlimit, hcord⟩ := Submission.wake_marked_germ_geometry
  refine ⟨B, hB, hx, hzero, ?_⟩
  intro c₀ hc₀ γ t₀ hγ hγ₀ ht₀ houtside
  obtain ⟨h, hanalytic, hregular, hpoint, hcommute, hmarked⟩ :=
    hcord c₀ hc₀ γ t₀ hγ hγ₀ ht₀ houtside
  obtain ⟨P, Q₁, Q₂, hpositive, hdegree, hfirst, hsecond⟩ :=
    Submission.marked_germ_common_polynomial c z h hinfinite hperiod hexact
      hmultiplier hsimple hlimit hanalytic hregular hpoint hcommute hmarked
  exact hnonreal (Submission.equal_degree_semiconjugacy_rigidity c hinfinite
    P Q₁ Q₂ hpositive hdegree hfirst hsecond)
