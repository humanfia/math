import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.relative_characteristic_wake.Locus
set_option linter.unusedVariables false

/-!
# `Submission.relative_characteristic_wake`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.relative_characteristic_wake`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/relative_characteristic_wake/`
belong to this obligation.
-/

theorem Submission.relative_characteristic_wake : ∀ (L H : Set ℂ), (fun (F : ℂ → ℕ → ℂ → ℂ) (r : OpenPartialHomeomorph ℂ ℂ → ℤ → ℝ → ℂ) => (fun (D : ℂ → OpenPartialHomeomorph ℂ ℂ → Prop) => L = closure {c : ℂ | c ∈ LeanEval.ComplexAnalysis.Mandelbar ∧ ∃ b : OpenPartialHomeomorph ℂ ℂ, D c b ∧ ∃ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) ∧ Filter.Tendsto (r b 404) Filter.atBot (nhds p)} → (H = connectedComponentIn {a : ℂ | ∃ p : ℂ, F a 5 p = p ∧ (∀ n : ℕ, 0 < n → n < 5 → F a n p ≠ p) ∧ ‖deriv (F a 10) p‖ < 1} (Complex.mk (-5883 / 5000) (447 / 2500))) → ∃ B : Set ℂ, IsOpen B ∧ (Complex.mk (-5883 / 5000) (447 / 2500)) ∈ B ∧ (0 : ℂ) ∉ closure B ∧ H ⊆ B ∧ ∀ c ∈ frontier B ∩ LeanEval.ComplexAnalysis.Mandelbar, c ∈ L ∩ closure (LeanEval.ComplexAnalysis.Mandelbar \ L)) (fun (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) => b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M)} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ b.source → b (F c 1 w) = (starRingEnd ℂ (b w)) ^ 2) ∧ Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ)))) (fun (c : ℂ) (n : ℕ) => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n) (fun (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) => b.symm (Complex.exp (Complex.ofReal (Real.rpow 1024 s) + Complex.ofReal (2 * Real.pi * (k : ℝ) / 1023) * Complex.I))) := by
  intro L H hL hH
  change H = connectedComponentIn
    Submission.Obl.relative_characteristic_wake.AttractingFive
    Submission.Seed.Mandelbar.cW at hH
  have hcanonical : L = Submission.Obl.relative_characteristic_wake.commonLandingLocus := by
    rw [hL]
    apply congrArg closure
    ext c
    change (c ∈ LeanEval.ComplexAnalysis.Mandelbar ∧
      ∃ b : OpenPartialHomeomorph ℂ ℂ,
        Submission.Obl.relative_characteristic_wake.Bottcher c b ∧
        ∃ p : ℂ,
          Filter.Tendsto (Submission.Obl.relative_characteristic_wake.ray b 371)
            Filter.atBot (nhds p) ∧
          Filter.Tendsto (Submission.Obl.relative_characteristic_wake.ray b 404)
            Filter.atBot (nhds p)) ↔
      c ∈ LeanEval.ComplexAnalysis.Mandelbar ∧
        Submission.Obl.relative_characteristic_wake.CharacteristicCommonLanding c
    exact and_congr_right fun hc =>
      Submission.Obl.relative_characteristic_wake.exists_bottcher_commonLanding_iff hc
  rw [hcanonical]
  exact Submission.Obl.relative_characteristic_wake.commonLandingLocus_wake hH
