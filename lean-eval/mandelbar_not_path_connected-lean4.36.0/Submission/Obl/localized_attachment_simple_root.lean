import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.localized_attachment_simple_root.SimpleRoot
set_option linter.unusedVariables false

/-!
# `Submission.localized_attachment_simple_root`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.localized_attachment_simple_root`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/localized_attachment_simple_root/`
belong to this obligation.

The proof is `simple_root_frozen`: the ray `371/1023` lands at a neutral point `p` of the relative
attachment. Accepted o111's neutral-cycle uniqueness makes `p` a fifth-return fixed point and
identifies `z` with a phase of `p`. The marked ray disks give a small phase, cusp exclusion makes
the cycle simple, and the localized fold of o065 puts `c` on the frontier of `H`.
-/

theorem Submission.localized_attachment_simple_root : ∀ (L H : Set ℂ) (c z : ℂ), (fun (F : ℂ → ℕ → ℂ → ℂ) (r : OpenPartialHomeomorph ℂ ℂ → ℤ → ℝ → ℂ) => (fun (D : ℂ → OpenPartialHomeomorph ℂ ℂ → Prop) => L = closure {c : ℂ | c ∈ LeanEval.ComplexAnalysis.Mandelbar ∧ ∃ b : OpenPartialHomeomorph ℂ ℂ, D c b ∧ ∃ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) ∧ Filter.Tendsto (r b 404) Filter.atBot (nhds p)} → (H = connectedComponentIn {a : ℂ | ∃ p : ℂ, F a 5 p = p ∧ (∀ n : ℕ, 0 < n → n < 5 → F a n p ≠ p) ∧ ‖deriv (F a 10) p‖ < 1} (Complex.mk (-5883 / 5000) (447 / 2500))) → c ∈ LeanEval.ComplexAnalysis.Mandelbar → c ∈ L ∩ closure (LeanEval.ComplexAnalysis.Mandelbar \ L) → ‖c - Complex.mk (-5883 / 5000) (447 / 2500)‖ ≤ 1 / 100 → (Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => F c n 0) ∧ F c 5 z = z ∧ (∀ n : ℕ, 0 < n → n < 5 → F c n z ≠ z) ∧ deriv (F c 10) z = 1 ∧ Filter.Tendsto (fun n : ℕ => F c (5 * n) c) Filter.atTop (nhds z)) → ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M} \ {z}) → deriv (deriv (F c 10)) z ≠ 0 ∧ c ∈ frontier H) (fun (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) => b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M)} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ b.source → b (F c 1 w) = (starRingEnd ℂ (b w)) ^ 2) ∧ Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ)))) (fun (c : ℂ) (n : ℕ) => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n) (fun (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) => b.symm (Complex.exp (Complex.ofReal (Real.rpow 1024 s) + Complex.ofReal (2 * Real.pi * (k : ℝ) / 1023) * Complex.I))) := by
  intro L H c z hL hH hcM hcA hcB hData _hsep
  exact Submission.Obl.localized_attachment_simple_root.simple_root_frozen
    L H c z hL hH hcM hcA hcB hData.2.2.1 hData.2.2.2.2.1 hData.2.2.2.2.2
