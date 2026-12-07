import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.Region
set_option linter.unusedVariables false

/-!
# `Submission.characteristic_ray_cover_first_quadrant_low`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/characteristic_ray_cover_first_quadrant_low/`
belong to this obligation.
-/

theorem Submission.characteristic_ray_cover_first_quadrant_low : ∀ (c : ℂ), (fun (F : ℂ → ℕ → ℂ → ℂ) (r : OpenPartialHomeomorph ℂ ℂ → ℤ → ℝ → ℂ) => (fun (D : ℂ → OpenPartialHomeomorph ℂ ℂ → Prop) => c ∈ LeanEval.ComplexAnalysis.Mandelbar → 0 ≤ Complex.re c → 0 ≤ Complex.im c → Complex.im c ≤ 1 → (‖c - Complex.mk (-5883 / 5000) (447 / 2500)‖ ≤ 1 / 100 ∨ (∀ b : OpenPartialHomeomorph ℂ ℂ, D c b → ∀ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) → 1 < ‖deriv (F c 10) p‖) ∨ Filter.Eventually (fun a : ℂ => a ∈ LeanEval.ComplexAnalysis.Mandelbar → ∀ b : OpenPartialHomeomorph ℂ ℂ, D a b → ∀ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) → ¬ Filter.Tendsto (r b 404) Filter.atBot (nhds p)) (nhds c))) (fun (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) => b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M)} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ b.source → b (F c 1 w) = (starRingEnd ℂ (b w)) ^ 2) ∧ Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ)))) (fun (c : ℂ) (n : ℕ) => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n) (fun (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) => b.symm (Complex.exp (Complex.ofReal (Real.rpow 1024 s) + Complex.ofReal (2 * Real.pi * (k : ℝ) / 1023) * Complex.I))) := by
  intro c hc hr hi hu
  exact Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover.frozen_of_regionAlternative hc
    (Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover.region_alternative hc hr hi hu)
