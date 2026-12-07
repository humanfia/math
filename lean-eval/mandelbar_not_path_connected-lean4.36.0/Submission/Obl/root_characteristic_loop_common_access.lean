import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.root_characteristic_loop_common_access.AccessLifting
import Submission.Obl.root_characteristic_loop_common_access.PeriodicLoop
import Submission.Obl.root_characteristic_loop_common_access.Landing
import Submission.Obl.root_characteristic_loop_common_access.BoettcherBoundary
import Submission.Obl.root_characteristic_loop_common_access.RootLanding
import Submission.Obl.root_characteristic_loop_common_access.FiniteRootFiber
import Submission.Obl.root_characteristic_loop_common_access.PeriodicRays
import Submission.Obl.root_characteristic_loop_common_access.RootPairReduction
import Submission.Obl.root_characteristic_loop_common_access.Assembly
import Submission.Obl.root_characteristic_loop_common_access.RootPortrait
import Submission.Obl.root_characteristic_loop_common_access.Final
import Submission.Obl.root_characteristic_loop_common_access.StripSep
set_option linter.unusedVariables false

/-!
# `Submission.root_characteristic_loop_common_access`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.root_characteristic_loop_common_access`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/root_characteristic_loop_common_access/`
belong to this obligation.
-/

open Submission.Obl.root_characteristic_loop_common_access in
theorem Submission.root_characteristic_loop_common_access : ∀ (c z : ℂ) (Ψ : ℂ → ℂ) (R : ℝ) (b : OpenPartialHomeomorph ℂ ℂ), (Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z ∧ (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) ∧ deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 ∧ deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 ∧ Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z)) → ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (w)‖ ≤ M} \ {z}) → (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) → (b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n w‖ ≤ M)} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ b.source → b (LeanEval.ComplexAnalysis.Tantibar c w) = (starRingEnd ℂ (b w)) ^ 2) ∧ Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ))) → ∃ (γ : C(unitInterval, ℂ)) (p : ℂ), (γ 1 = γ 0 + 1 ∧ (∀ s : unitInterval, (γ s).re < -R - 2 ∧ ¬ (∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n (Ψ (γ s))‖ ≤ M)) ∧ (∀ (s t : unitInterval) (k : ℤ), γ s = γ t + (k : ℂ) → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧ (∀ (s t : unitInterval) (k : ℤ), γ s ≠ starRingEnd ℂ (γ t) + 1 / 2 + (k : ℂ))) ∧ (∃ δ : C(unitInterval, ℂ), δ 0 = p ∧ ∀ s : unitInterval, s ≠ 0 → δ s ∈ (pathComponentIn {ξ : ℂ | ∃ n : ℕ, (ξ - (n : ℂ)).re < -R ∧ ¬ (∃ M : ℝ, ∀ k : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) k (Ψ (ξ - (n : ℂ)))‖ ≤ M)} (γ 0))) ∧ (∃ δ : C(unitInterval, ℂ), δ 0 = p ∧ ∀ s : unitInterval, s ≠ 0 → δ s ∈ (pathComponentIn {ξ : ℂ | ∃ n : ℕ, (ξ - (n : ℂ)).re < -R ∧ ¬ (∃ M : ℝ, ∀ k : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) k (Ψ (ξ - (n : ℂ)))‖ ≤ M)} (starRingEnd ℂ (γ 0) + 1 / 2))) := by
  intro c z Ψ R b hdata hroot hΨ hb
  have hrep : RepellingData c Ψ R := ⟨hΨ.1, hΨ.2.1, hΨ.2.2.1⟩
  have hboettcher : BoettcherData c b :=
    ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2⟩
  have hl : UniformRadialLanding b.symm := hboettcher.uniformRadialLanding
    hdata.2.1 hdata.2.2.1 hdata.2.2.2.1 hdata.2.2.2.2.1 hdata.2.2.2.2.2.1 hdata.2.2.2.2.2.2
  have hcard := root_fiber_at_most_two hdata hΨ hb hrep hboettcher hl
  have hfl := flowerData_of_hyp hdata hΨ R le_rfl
  obtain ⟨hcube, hi, hf, hper, hd, hd2, ht⟩ := hdata
  apply realize_characteristic_access hrep
  exact characteristicAccess_of_middleSep middleSep hcube hi hf hper hd hd2 ht hroot hrep
    hΨ.2.2.2 hboettcher hcard hfl
