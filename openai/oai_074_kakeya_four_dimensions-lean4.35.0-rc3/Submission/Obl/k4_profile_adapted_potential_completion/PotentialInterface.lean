-- Adapted from this LOT tree, o204, session x1044, split s109,
-- PotentialInterface.lean and AdaptedInterface.lean; earlier potential definitions
-- came from o204, session x0884, commit 0fdb5ee.
import Submission.Obl.k4_profile_adapted_potential_completion.Interface

set_option linter.unusedVariables false

namespace Submission.Obl.k4_profile_adapted_potential_completion

noncomputable section

/-- A fixed polynomial potential on genuine narrow charts. The residual is
the ORIGINAL parent's native signal. Every line keeps its own intercept;
no original fine-packet reference comparison is asserted here. -/
def PotentialAtlas
    (Nk L : ℝ) (W : ℕ) (ω : Fin W → ℝ) (ν : Fin W → MeasureTheory.Measure Ln)
    (E : Fin W → Set Ev) (B : Fin W → ℝ)
    (m : ℕ) (s r : ℕ → ℝ) (T : ℕ → ℕ) (nw : ℕ → ℝ)
    (gain κ : ℝ) (Mf Df q : ℕ) (α e : ℝ)
    (C : ℕ) (lev : Fin C → ℕ) (γ : Fin C → Fin W) (j : Fin C → ℕ)
    (R : Fin C → Po) (A : Fin C → Set Ln) (F : Fin C → Set Ev)
    (H : Fin W → Set Ev) : Prop :=
  ∃ (i : ℕ) (β : ℝ), i < m ∧ 1/4 ≤ s i ∧ s i ≤ 1/2 ∧ 0 < β ∧ β ≤ gain ∧
  ∃ (C₂ : ℕ) (parent : Fin C₂ → Fin C)
    (c₂ u₂ : Fin C₂ → P2) (Q₂ : Fin C₂ → Matrix (Fin 2) (Fin 2) ℝ)
    (A₂ : Fin C₂ → Set Ln) (F₂ : Fin C₂ → Set Ev)
    (P₂ : Fin C₂ → MvPolynomial (Fin 3) ℝ)
    (lst₂ : Fin W → Ob → Finset (Fin C₂)),
    (C₂ : ℝ) ≤ Nk ^ Mf ∧
    (∀ b b', b ≠ b' → γ (parent b) = γ (parent b') →
      j (parent b) = j (parent b') → Disjoint (A₂ b) (A₂ b')) ∧
    (∀ w o, ((lst₂ w o).card : ℝ) ≤ Nk ^ α) ∧
    (∀ b, lev (parent b) = i ∧
      ch Nk Mf Df (Nk ^ α) (T i) (j (parent b) : ℝ) (r i)
        (B (γ (parent b))) (E (γ (parent b))) (c₂ b) (u₂ b) (Q₂ b) (R (parent b))
        (A₂ b) (F₂ b)
        (∀ p ∈ F₂ b, b ∈ lst₂ (γ (parent b))
          (obs (B (γ (parent b))) (δ Nk L) p)) ∧
      A₂ b ⊆ A (parent b) ∧ F₂ b ⊆ F (parent b) ∧
      Nk ^ (-(nw i + β*L + α)) ≤ |Matrix.det (Q₂ b)| * (4 : ℝ) ^ T i ∧
      |Matrix.det (Q₂ b)| * (4 : ℝ) ^ T i ≤ Nk ^ (-(nw i + β*L)) ∧
      (P₂ b).totalDegree ≤ q ∧ (∀ a, |(P₂ b).coeff a| ≤ Nk ^ Mf) ∧
      ∀ l ∈ A₂ b,
        ∀ t ∈ Set.Icc ((j (parent b) : ℝ)/(2 : ℝ)^T i)
          (((j (parent b) : ℝ)+1)/(2 : ℝ)^T i),
          |(MvPolynomial.eval (xp l t) (R (parent b)) -
              MvPolynomial.eval (fun a : Fin 3 => (xp l t) a.castSucc) (P₂ b)) -
            (MvPolynomial.eval (xp l ((j (parent b) : ℝ)/(2 : ℝ)^T i)) (R (parent b)) -
              MvPolynomial.eval
                (fun a : Fin 3 => (xp l ((j (parent b) : ℝ)/(2 : ℝ)^T i)) a.castSucc)
                (P₂ b))| ≤
            Nk ^ α * δ Nk (r i + e * (Real.log ((2 : ℝ)^T i)/Real.log Nk))) ∧
    (∀ b : Fin C, i < lev b →
      (2 : ℝ)^T i * Nk^(β*L + |nw i| + 4*α) ≤ (2 : ℝ)^T (lev b) →
      (({a : Fin C₂ | γ (parent a) = γ b ∧ (F₂ a ∩ F b).Nonempty}).ncard : ℝ) ≤
        Nk^α) ∧
    ENNReal.ofReal (Nk^(-α)*κ⁻¹/16) ≤
      ∑ b, ENNReal.ofReal (ω (γ (parent b))) *
        ((ν (γ (parent b))).prod MeasureTheory.volume) (F₂ b ∩ H (γ (parent b)))

/-- The reference-completion engine is GIVEN the common old-native
potentials and full-block own-intercept fits. It must prove the actual
earlier-entry and full-original-reference comparison, rather than assume it. -/
def PotentialCompletionDs
    (cc J D q : ℕ) (d₁ κ₁ S η ρ e : ℝ) (m : ℕ) (s : ℕ → ℝ)
    (gain δ₀ u0 : ℝ) : Prop :=
  ∀ N K L d W ω ν E P B f g G, pb N K L d S η W ω ν E P B f g G →
    (∀ r : ℝ, 0 ≤ r → r ≤ L → |f r - f 0 - d₁*r| ≤ δ₀*L) →
    ∀ Mp Dp Mf Df : ℕ, ∃ M₀ D₀ : ℕ,
    ∀ Mi Di : ℕ, M₀ ≤ Mi → D₀ ≤ Di → ∀ τ : ℝ, 0 < τ →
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
        wi (N k) L (W k) (ω k) (ν k) (E k) (B k) m r T nw gain Mi Di τ ∨
          cd cc J D (N k) L (W k) (ν k) (B k) Mi d₁ ρ gain τ r T C lev γ j A H

/-- Completion chooses the profile accuracy before seeing a source problem.
The dimension deficit is retained in this budget, including when d₁ is near one. -/
def AdaptedCompletionAssertion : Prop :=
  mk → ∀ cc : ℕ, 1 ≤ cc → ∀ d₁ κ₁ S η ρ : ℝ,
    0 ≤ d₁ → d₁ < 1 → 0 < κ₁ → κ₁ ≤ 1 → 0 < S → 0 < η → 0 < ρ → d₁+ρ < 1 →
    ∀ q : ℕ, ∀ e : ℝ, 0 < e → e ≤ 1/8 →
    ∃ Dc : ℕ, ∀ D : ℕ, Dc ≤ D → ∀ J : ℕ, 1 ≤ J → JointJetBound D J →
    ∃ e0 θ : ℝ, 0 < e0 ∧ e0 ≤ 1/8 ∧ 0 < θ ∧ θ ≤ (1-d₁)*ρ/1000 ∧
    ∀ (m : ℕ) (s : ℕ → ℝ) (gain δ₀ u0 : ℝ),
      grid κ₁ ρ m s gain δ₀ u0 → δ₀ ≤ θ*gain →
      gain ≤ e0 → gain ≤ e*κ₁^2/64 →
      PotentialCompletionDs cc J D q d₁ κ₁ S η ρ e m s gain δ₀ u0


end
end Submission.Obl.k4_profile_adapted_potential_completion
