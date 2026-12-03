import Mathlib
import ChallengeDeps

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace Submission.Obl.br3_finite_gevrey_packet_frame

abbrev E2 := EuclideanSpace ℝ (Fin 2)

def PhaseClass (a₀ a₁ A σ : ℝ) (ζ : E2 → E2 → E2)
    (Φ : ℝ → E2 → E2 → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry (fun c => Function.uncurry (Φ c))) ∧
  ContDiff ℝ ∞ (Function.uncurry ζ) ∧
  (∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) ∧
  (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧
    σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) ∧
  (∀ (k : ℕ) (q : E2 × E2),
    ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤
      A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) ∧
  (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)

def Win (R : ℝ) (M : ℕ → ℝ) (ψ : E2 → ℂ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ (∀ v, ψ v ≠ 0 → ‖v‖ ≤ R) ∧
    ∀ k v, ‖iteratedFDeriv ℝ k ψ v‖ ≤ M k

noncomputable def atom (Φ : ℝ → E2 → E2 → ℝ) (lam s : ℝ)
    (V X : E2) (η : E2 → ℂ) (v : E2) : ℂ :=
  ((s⁻¹ : ℝ) : ℂ) * η (s⁻¹ • (v - V)) *
    Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)))

noncomputable def test (Φ : ℝ → E2 → E2 → ℝ) (lam c ρ : ℝ)
    (V X : E2) (ψ f : E2 → ℂ) : ℂ :=
  ((ρ⁻¹ : ℝ) : ℂ) * ∫ v,
    Complex.exp (Complex.I * ((lam * Φ c X v : ℝ) : ℂ)) * ψ (ρ⁻¹ • (v - V)) * f v

noncomputable def modAtom (Φ : ℝ → E2 → E2 → ℝ) (lam s : ℝ)
    (V X ξ : E2) (w : E2 → ℂ) (v : E2) : ℂ :=
  atom Φ lam s V X w v *
    Complex.exp (-(Complex.I * ((lam * inner ℝ ξ (v - V) : ℝ) : ℂ)))

def MixedDecay : Prop :=
  ∀ (a₀ A R D r₀ : ℝ) (M B : ℕ → ℝ) (K : ℕ),
    0 < a₀ → 1 ≤ A → 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
    ∀ lam : ℝ, 2 ≤ lam → ∀ (a₁ σ : ℝ) (ζ : E2 → E2 → E2)
    (Φ : ℝ → E2 → E2 → ℝ), (σ = 1 ∨ σ = -1) → PhaseClass a₀ a₁ A σ ζ Φ →
    ∀ s : ℝ, s = lam ^ (-(1 : ℝ) / 2) → ∀ c ρ : ℝ,
    c ∈ Set.Icc (0 : ℝ) 1 → s ≤ ρ → ρ ≤ 1 →
    ∀ (W Y V X ξ : E2) (ψ w : E2 → ℂ),
    ‖W‖ ≤ R → ‖Y‖ ≤ R → ‖X‖ ≤ D → Win R M ψ → Win r₀ B w →
    ‖test Φ lam c ρ W Y ψ (modAtom Φ lam s V X ξ w)‖ ≤
      C * (s / ρ) * ((1 + s⁻¹ *
        ‖ζ V (Y - c • V) - ζ V (X - (1 / 2 : ℝ) • V) - ξ‖)⁻¹) ^ K

def SquarePartition (χ : E2 → ℝ) (K : ℝ) : Prop :=
  1 ≤ K ∧ ContDiff ℝ ∞ χ ∧ (∀ v, 0 ≤ χ v ∧ χ v ≤ 1) ∧
  (∀ v, χ v ≠ 0 → ‖v‖ ≤ 2) ∧
  (∀ k v, ‖iteratedFDeriv ℝ k χ v‖ ≤ K ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) ∧
  (∀ v : E2, HasSum (fun z : Fin 2 → ℤ =>
    χ (v - WithLp.toLp 2 (fun j => (z j : ℝ))) ^ 2) 1)

end Submission.Obl.br3_finite_gevrey_packet_frame
