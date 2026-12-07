import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.PreparedPassage
import Submission.Obl.transit_attracting_asymptotics.Model
import Submission.Obl.transit_gate_passage.FamilyChannel
import Submission.Obl.transit_gate_passage.RadiusChoice
import Submission.Obl.transit_gate_passage.AffineTools
import Submission.Obl.transit_gate_passage.RootChoice
import Submission.Obl.transit_gate_passage.ModelEstimates
import Submission.Obl.transit_gate_passage.TubeChannel
import Submission.Obl.transit_gate_passage.ModelChannel
import Submission.Obl.transit_gate_passage.ModelEndpoints
import Submission.Obl.transit_gate_passage.PreparedFamily
import Submission.Obl.transit_gate_passage.FamilyGeometry
import Submission.Obl.transit_gate_passage.ModelStep
import Submission.Obl.transit_gate_passage.FamilyEndpoints
import Submission.Obl.transit_gate_passage.TerminalWindow
import Mathlib
import ChallengeDeps
import Submission.Obl.transit_gate_passage.LogBranches
import Submission.Obl.transit_gate_passage.SymmetricPhase
import Submission.Obl.transit_gate_passage.Landing
import Submission.Obl.transit_gate_passage.UnitContinuity
import Submission.Obl.transit_gate_passage.UnitNormalization
import Submission.Obl.transit_gate_passage.ResidueLimits
import Submission.Obl.transit_gate_passage.EndpointLimits
set_option linter.unusedVariables false

/-!
# `Submission.transit_gate_passage`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.transit_gate_passage`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/transit_gate_passage/`
belong to this obligation.
-/

theorem Submission.transit_gate_passage : ∀ (c z : ℂ), Complex.im (c ^ 3) ≠ 0 → Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) → (∃ r₀ B₀ : ℝ, 0 < r₀ ∧ 0 < B₀ ∧ ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, dist a c < δ → (∀ v : ℂ, dist v z < ρ → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 5 v ≠ v) → ∃ s t : ℂ, dist s z < min ρ r₀ ∧ dist t z < min ρ r₀ ∧ s ≠ t ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 5 s = t ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 5 t = s ∧ (∀ w : ℂ, dist w z < r₀ → (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 10 w = w ↔ w = s ∨ w = t)) ∧ deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 10) t = starRingEnd ℂ (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 10) s) ∧ deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 10) s ≠ 1 ∧ |((2 * (Real.pi : ℂ) * Complex.I) / Complex.log (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 10) s)).im| ≤ B₀) → ∀ (q β : ℂ) (u ψi ψo : ℂ → ℂ), q = deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z / 2 → β = 1 - deriv (deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10))) z / (6 * q ^ 2) → (∀ w : ℂ, u w = -1 / (q * (w - z))) → (∀ w : ℂ, ψi w = u w - β * Complex.log (u w)) → (∀ w : ℂ, ψo w = u w - β * Complex.log (-u w)) → ∃ (χ : ℂ → ℂ → ℂ) (κ : ℂ → ℂ) (M₀ : ℝ), ∀ ρ H H₂ ε : ℝ, 0 < ρ → 0 < H → 0 < H₂ → 0 < ε → ∃ X : ℝ, ∀ xin xout : ℝ, X ≤ xin → xout ≤ -X → ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, dist a c < δ → (∀ v : ℂ, dist v z < ρ → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 5 v ≠ v) → |(κ a).im| ≤ M₀ ∧ (∀ w : ℂ, 1 + |(u w).im| < (u w).re → xin ≤ (ψi w).re → (ψi w).re ≤ xin + 2 → |(ψi w).im| ≤ H → ‖χ a w - ψi w‖ < ε) ∧ (∀ v : ℂ, 1 + |(u v).im| < -(u v).re → xout - 2 ≤ (ψo v).re → (ψo v).re ≤ xout + 4 → |(ψo v).im| ≤ H₂ → ‖χ a v - (ψo v - κ a)‖ < ε) ∧ (∀ w : ℂ, 1 + |(u w).im| < (u w).re → xin ≤ (ψi w).re → (ψi w).re ≤ xin + 2 → |(ψi w).im| ≤ H → ∃ n₀ : ℕ, (1 + |(u (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n₀) w)).im| < -(u (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n₀) w)).re ∧ xout ≤ (ψo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n₀) w)).re ∧ (ψo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n₀) w)).re ≤ xout + 3 / 2 ∧ |(ψo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n₀) w)).im| ≤ H + M₀ + 1) ∧ ∀ n : ℕ, n ≤ n₀ + 2 → ‖χ a (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n) w) - (χ a w + (n : ℂ))‖ < ε) := by
  intro c z _ _ hfix _ hd hdd _ _ q β u ψi ψo hq hβ hu hψi hψo
  obtain ⟨hqne, s, e, R, C, hβreal, _⟩ :=
    Submission.Obl.transit_attracting_asymptotics.normalized_model hfix hd hdd hq hβ
  obtain ⟨p⟩ := Submission.Obl.transit_gate_passage.exists_preparedFamily c z q
    (Submission.Obl.normalized_fatou_coordinates_five.bcoef e)
    hfix hd hdd hq (hβreal.symm.trans hβ)
  have hui : ψi = fun w => Submission.Obl.transit_gate_passage.baseIncoming
      (Submission.Obl.normalized_fatou_coordinates_five.bcoef e) (q * (w - z)) := by
    funext w
    rw [hψi, hu, hβreal]
    rfl
  have huo : ψo = fun w => Submission.Obl.transit_gate_passage.baseOutgoing
      (Submission.Obl.normalized_fatou_coordinates_five.bcoef e) (q * (w - z)) := by
    funext w
    rw [hψo, hu, hβreal]
    simp only [Submission.Obl.transit_gate_passage.baseOutgoing, neg_div, neg_neg]
  have hue : u = fun w => -1 / (q * (w - z)) := funext hu
  rw [hui, huo, hue]
  refine ⟨p.coordinate, p.phase, 0, ?_⟩
  intro ρ H H₂ ε hρ hH hH₂ hε
  simpa only [Submission.Obl.transit_gate_passage.incomingBox,
    Submission.Obl.transit_gate_passage.outgoingWindow, and_imp] using
    p.passage hqne ρ H H₂ ε hρ hH hH₂ hε
