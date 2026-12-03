import Submission.Obl.k4_profile_adapted_potential_completion.PotentialInterface

set_option linter.unusedVariables false

namespace Submission.Obl.k4_profile_adapted_potential_completion

noncomputable section

/-- Quadratic completion chooses its relation degree before the fit exponent.
It treats all degree-at-most-two potentials, including zero and linear ones. -/
def QuadraticAssertion : Prop :=
  mk → ∀ cc : ℕ, 1 ≤ cc → ∀ d₁ κ₁ S η ρ : ℝ,
    0 ≤ d₁ → d₁ < 1 → 0 < κ₁ → κ₁ ≤ 1 → 0 < S → 0 < η → 0 < ρ → d₁+ρ < 1 →
    ∃ Dc : ℕ, ∀ D : ℕ, Dc ≤ D → ∀ J : ℕ, 1 ≤ J → JointJetBound D J →
    ∀ e : ℝ, 0 < e → e ≤ 1/8 →
    ∃ e0 θ : ℝ, 0 < e0 ∧ e0 ≤ 1/8 ∧ 0 < θ ∧ θ ≤ (1-d₁)*ρ/1000 ∧
    ∀ (m : ℕ) (s : ℕ → ℝ) (gain δ₀ u0 : ℝ),
      grid κ₁ ρ m s gain δ₀ u0 → δ₀ ≤ θ*gain →
      gain ≤ e0 → gain ≤ e*κ₁^2/64 →
      PotentialCompletionDs cc J D 2 d₁ κ₁ S η ρ e m s gain δ₀ u0

/-- Reduction fixes the quadratic format before the requested final loss and
the quadratic slack. It retains the original path, priors, quadratics and H. -/
def ReductionDs
    (cc J D q : ℕ) (d₁ κ₁ S η ρ e e1 : ℝ) (m : ℕ) (s : ℕ → ℝ)
    (gain δ₀ u0 : ℝ) : Prop :=
  ∀ N K L d W ω ν E P B f g G, pb N K L d S η W ω ν E P B f g G →
    (∀ r : ℝ, 0 ≤ r → r ≤ L → |f r - f 0 - d₁*r| ≤ δ₀*L) →
    ∀ Mp Dp Mf Df : ℕ, ∃ M2 D2 M₀ D₀ : ℕ,
    ∀ Mi Di : ℕ, M₀ ≤ Mi → D₀ ≤ Di → ∀ τ : ℝ, 0 < τ →
    ∀ α2 : ℝ, 0 < α2 → α2 ≤ 1 →
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ σ : ℝ, 0 < σ ∧ ∃ k₀ : ℕ,
    ∀ k, k₀ ≤ k → ∀ r T nw κ C lev par γ j c u Q R A F lst,
      path (N k) L (W k) (ω k) (ν k) (E k) (B k) f κ₁ m s δ₀ Mp Dp σ
        r T nw κ C lev par γ j c u Q R A F lst →
      ∀ H : Fin (W k) → Set Ev,
        (∀ w, MeasurableSet (H w) ∧ H w ⊆
          {p | ∃ b : Fin C, lev b = m-1 ∧ γ b = w ∧ p ∈ F b}) →
        ENNReal.ofReal (κ⁻¹/2) ≤
          ∑ w, ENNReal.ofReal (ω k w) * ((ν k w).prod MeasureTheory.volume) (H w) →
        PotentialAtlas (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw
          gain κ Mf Df q α e C lev γ j R A F H →
        (wi (N k) L (W k) (ω k) (ν k) (E k) (B k) m r T nw gain Mi Di τ ∨
          cd cc J D (N k) L (W k) (ν k) (B k) Mi d₁ ρ gain τ r T C lev γ j A H) ∨
        PotentialAtlas (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw
          gain κ M2 D2 2 α2 e1 C lev γ j R A F H

/-- Fixed-degree reduction chooses a coarser fit and its profile tolerance
after the jet exponent, before any grid, source or output loss. -/
def ReductionAssertion : Prop :=
  mk → ∀ cc : ℕ, 1 ≤ cc → ∀ d₁ κ₁ S η ρ : ℝ,
    0 ≤ d₁ → d₁ < 1 → 0 < κ₁ → κ₁ ≤ 1 → 0 < S → 0 < η → 0 < ρ → d₁+ρ < 1 →
    ∀ q : ℕ, ∀ e : ℝ, 0 < e → e ≤ 1/8 →
    ∃ Dc : ℕ, ∀ D : ℕ, Dc ≤ D → ∀ J : ℕ, 1 ≤ J → JointJetBound D J →
    ∃ e1 e0 θ : ℝ, 0 < e1 ∧ e1 ≤ e ∧ e1 ≤ 1/8 ∧ 0 < e0 ∧ 0 < θ ∧
    ∀ (m : ℕ) (s : ℕ → ℝ) (gain δ₀ u0 : ℝ),
      grid κ₁ ρ m s gain δ₀ u0 → δ₀ ≤ θ*gain →
      gain ≤ e0 → gain ≤ e*κ₁^2/64 →
      ReductionDs cc J D q d₁ κ₁ S η ρ e e1 m s gain δ₀ u0

end
end Submission.Obl.k4_profile_adapted_potential_completion
