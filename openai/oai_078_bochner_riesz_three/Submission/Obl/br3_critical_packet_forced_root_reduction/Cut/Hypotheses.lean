/-
Adapted from this LOT tree, obligation o139, branch x0504 at commit abe84e0,
file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/Hypotheses.lean (Cut/ files by session x0506, merged by x0504).
Only the namespace and module paths were changed.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Systems

/-!
# The two analytic hypotheses of the frozen statement

`MovingCoherence` is the moving-time, independent-window physical coherence
estimate (the conclusion of the sibling o138): total analysis (`d = 0`), one
normal strip (`d = 1`) and one cell (`d = 2`). Its body is the frozen text with
the phase class written through the accepted `PhaseClass` (definitionally the
frozen `Θ`) and the window class written out.

`PositiveTransport` is the accepted `Submission.Lib.BR3PacketCredit.PositiveTransport`.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

/-- A window of the frozen class `Ω R M`. -/
def WindowClass (R : ℝ) (M : ℕ → ℝ) (ψ : E2 → ℂ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ v, ψ v ≠ 0 → ‖v‖ ≤ R) ∧
    ∀ k v, ‖iteratedFDeriv ℝ k ψ v‖ ≤ M k

/-- The frozen moving-time coherence hypothesis. -/
def MovingCoherence : Prop :=
  ∀ (R a₀ a₁ : ℝ) (A M : ℕ → ℝ) (J : ℕ), 1 ≤ R → 0 < a₀ → 0 < J →
  ∃ C : ℝ, 0 < C ∧ ∀ (σ : ℝ) (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ),
    PhaseClass a₀ a₁ A σ ζ Φ →
    ∀ (s ρ c₀ : ℝ) (U : E2 →ₗᵢ[ℝ] E2) (V X : E2) (f : E2 → ℂ) (d : ℕ),
    0 < s → s ≤ ρ → ρ ≤ 1 → c₀ ∈ Set.Icc (0 : ℝ) 1 → d ≤ 2 →
    MeasureTheory.MemLp f 2 →
    (∀ v, f v ≠ 0 → ‖v - V‖ ≤ R * ρ ∧ (d ≠ 0 → |(U (v - V)) 1| ≤ s) ∧
      (d = 2 → ‖v - V‖ ≤ s)) →
    ∀ (m : ℕ) (c : Fin m → ℝ) (W Y : Fin m → E2) (ψ : Fin m → E2 → ℂ)
      (χ : Fin m → Fin J),
    (∀ O, c O ∈ Set.Icc (0 : ℝ) 1 ∧ |c O - c₀| ≤ (s / ρ) ^ 2 ∧ ‖W O - V‖ ≤ R * ρ ∧
      WindowClass R M (ψ O) ∧
      (d ≠ 0 → InRect U X (if d = 1 then s else s ^ 2 / ρ) (s ^ 2 / ρ)
        (Y O + (c₀ - c O) • W O))) →
    (∀ O O', O ≠ O' → χ O = χ O' → ρ ≤ ‖W O - W O'‖ ∨
      s ^ 2 / ρ ≤ ‖(Y O + (c₀ - c O) • W O) - (Y O' + (c₀ - c O') • W O')‖) →
    (∑ O, ‖((ρ⁻¹ : ℝ) : ℂ) * ∫ v, Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * Φ (c O) (Y O) v : ℝ) : ℂ)) *
        ψ O (ρ⁻¹ • (v - W O)) * f v‖ ^ 2) ≤ C * (s / ρ) ^ d * ∫ v, ‖f v‖ ^ 2

end Submission.Obl.br3_critical_packet_forced_root_reduction
