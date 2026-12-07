import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.simple_parabolic_five_component_gate.Assembly

/-!
# `Submission.simple_parabolic_five_component_gate`

At a simple characteristic period-five parabolic parameter `c` on the frontier of the marked
attracting component `H`, nearby parameters outside `closure H` have no nearby fifth-return fixed
points. The proof (see `Assembly.lean`) localizes `H` near the centre by a quadratic-like
renormalization of `f_a^5` around the critical point, proves parameter transversality at the
parabolic cycle by an explicit estimate, and applies a local fold lemma together with a
parametrization of the attracting parameters by their fixed point.
-/

theorem Submission.simple_parabolic_five_component_gate : ∀ (H : Set ℂ) (c z : ℂ), H = connectedComponentIn {a : ℂ | ∃ p : ℂ, Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 5 p = p ∧ (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) n p ≠ p) ∧ ‖deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 10) p‖ < 1} (Complex.mk (-5883 / 5000) (447 / 2500)) → c ∈ frontier H → (Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n 0) ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 z = z ∧ (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n z ≠ z) ∧ deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 ∧ deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 ∧ Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c) Filter.atTop (nhds z)) → ∃ r : ℝ, 0 < r ∧ ∀ c' : ℂ, dist c' c < r → c' ∉ closure H → ∀ w : ℂ, dist w z < r → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c') 5 w ≠ w := by
  intro H c z hH hc hdata
  rcases hdata with ⟨-, -, hfix, -, hd, hd2, hlimit⟩
  subst hH
  exact Submission.Obl.simple_parabolic_five_component_gate.gate hc hfix hd hd2 hlimit
