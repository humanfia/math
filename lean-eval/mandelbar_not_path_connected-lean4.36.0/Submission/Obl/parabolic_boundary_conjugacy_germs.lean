import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.parabolic_boundary_conjugacy_germs.Assembly
import Submission.Obl.parabolic_boundary_conjugacy_germs.JordanApproach
set_option linter.unusedVariables false

/-!
# `Submission.parabolic_boundary_conjugacy_germs`

Connected approach regions in the Jordan domain ensure that local inverse branches
preserve its interior. The boundary dynamics then transport the given analytic chart
to each boundary point.
-/

theorem Submission.parabolic_boundary_conjugacy_germs : ∀ (c z : ℂ) (U : Set ℂ) (e : OpenPartialHomeomorph ℂ ℂ) (b : ℂ → ℂ), IsOpen U → IsConnected U → Bornology.IsBounded U → z ∈ frontier U → (∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ Set.range γ = frontier U) → Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) U U → Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) (frontier U) (frontier U) → (∀ n : ℕ, ∀ w : ℂ, w ∈ frontier U → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n)) w ≠ 0) → (∀ V : Set ℂ, IsOpen V → z ∈ V → ∀ x : ℂ, x ∈ frontier U → ∃ n : ℕ, ∃ y : ℂ, y ∈ V ∩ frontier U ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) y = x) → (U ⊆ e.source ∧ z ∈ e.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => e w) e.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => e.symm w) e.target ∧ (fun w : ℂ => e w) '' U = (starRingEnd ℂ) '' U ∧ (∀ w : ℂ, w ∈ U → e (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10 w) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) 10 (e w))) → ContinuousOn b (closure U) → Set.BijOn b (closure U) (closure ((starRingEnd ℂ) '' U)) → Set.EqOn b (fun w : ℂ => e w) U → ∀ x : ℂ, x ∈ frontier U → ∃ v : OpenPartialHomeomorph ℂ ℂ, x ∈ v.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => v w) v.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => v.symm w) v.target ∧ Set.EqOn (fun w : ℂ => v w) b (closure U ∩ v.source) := by
  intro c z U e b hU hUc hUb hz hJ hFU hFB hder hcover hepack hb hbb hbe
  obtain ⟨hUe, hze, he, he', heU, hconj⟩ := hepack
  exact Submission.Obl.parabolic_boundary_conjugacy_germs.germs_of_approach
    c z U e b hU hFU hFB hder hcover hze he he' heU hconj hb hbb hbe
    (fun x hx ε hε => Submission.Obl.parabolic_boundary_conjugacy_germs.jordan_approach
      hU hUc hUb hJ hx hε)
