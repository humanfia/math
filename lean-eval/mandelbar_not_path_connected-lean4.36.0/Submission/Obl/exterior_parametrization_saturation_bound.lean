import Submission.Port.RealIrreducible
import Submission.Obl.exterior_parametrization_saturation_bound.ParametricBound
import Submission.Obl.exterior_parametrization_saturation_bound.Basin
set_option linter.unusedVariables false

/-!
# `Submission.exterior_parametrization_saturation_bound`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.exterior_parametrization_saturation_bound`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/exterior_parametrization_saturation_bound/`
belong to this obligation.
-/

theorem Submission.exterior_parametrization_saturation_bound : ∀ c : ℂ, ∀ U V : Set ℂ, IsOpen U → Set.Nonempty U → Bornology.IsBounded U → Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) U U → ∀ p q H e b g : ℂ → ℂ, Differentiable ℂ p → (∃ t : ℂ, p t ≠ p 0) → Continuous q → (∀ t : ℂ, p (H t) = (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) (p t)) → (∀ t : ℂ, q (H t) = (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) 10) (q t)) → (∀ w : ℂ, w ∈ V → ∃ t : ℂ, p t = w ∧ q t = e w) → ∀ d : ℕ, 2 ≤ d → ∀ R : ℝ, 1 ≤ R → DifferentiableOn ℂ g {w : ℂ | R < ‖w‖} → Filter.Tendsto (fun t : ℂ => ‖b t‖) (Filter.cocompact ℂ) Filter.atTop → Filter.Eventually (fun t : ℂ => g (b t) = p t) (Filter.cocompact ℂ) → (∀ w : ℂ, R < ‖w‖ → g (w ^ d) = (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) (g w)) → ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ, (x, y) ∈ closure (⋃ n : ℕ, (Nat.iterate (Prod.map (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) 10)) n) '' ((fun w : ℂ => (w, e w)) '' V)) → ‖x‖ ≤ r → ‖y‖ ≤ s := by
  intro c U V hUo hUn hUb hUm p q H e b g hp hne hq hpH hqH hgraph
    d hd R hR hg hb heq hgpow
  obtain ⟨a, ε, hε, hball⟩ :=
    Submission.Obl.exterior_parametrization_saturation_bound.exists_escapeRate_zero_disk
      hUn hUo hUb hUm
  exact Submission.Obl.exterior_parametrization_saturation_bound.saturation_bound_of_entire_parametrization_exterior
    hd hR hp hne hq hpH hqH hgraph hg hb heq hgpow hε hball
