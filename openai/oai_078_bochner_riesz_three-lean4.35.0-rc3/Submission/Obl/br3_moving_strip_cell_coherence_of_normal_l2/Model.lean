import Mathlib
import ChallengeDeps

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2

open MeasureTheory
open scoped ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def Rectangle (U : Plane →ₗᵢ[ℝ] Plane) (X : Plane) (s d : ℝ) (x : Plane) : Prop :=
  |(U (x - X)) 0| ≤ s ∧ |(U (x - X)) 1| ≤ d

def Phase (a₀ a₁ : ℝ) (A : ℕ → ℝ) (σ : ℝ)
    (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ) : Prop :=
  (σ = 1 ∨ σ = -1) ∧
  ContDiff ℝ ∞ (Function.uncurry (fun c => Function.uncurry (Φ c))) ∧
  ContDiff ℝ ∞ (Function.uncurry ζ) ∧
  (∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w =
    inner ℝ u (fderiv ℝ (ζ v) p w)) ∧
  (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧
    σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) ∧
  (∀ (k : ℕ) (q : Plane × Plane),
    ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤ A k) ∧
  (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v,
    HasGradientAt (Φ c x) (ζ v (x - c • v)) v)

def Window (R : ℝ) (M : ℕ → ℝ) (ψ : Plane → ℂ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ (∀ v, ψ v ≠ 0 → ‖v‖ ≤ R) ∧
    ∀ k v, ‖iteratedFDeriv ℝ k ψ v‖ ≤ M k

noncomputable def test (Φ : ℝ → Plane → Plane → ℝ) (s ρ c : ℝ)
    (W Y : Plane) (ψ f : Plane → ℂ) : ℂ :=
  ((ρ⁻¹ : ℝ) : ℂ) * ∫ v,
    Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * Φ c Y v : ℝ) : ℂ)) *
      ψ (ρ⁻¹ • (v - W)) * f v

/-- The continuous hypothesis in the frozen obligation. -/
def ContinuousNormalStrip : Prop :=
  ∀ (R a₀ a₁ : ℝ) (A : ℕ → ℝ), 1 ≤ R → 0 < a₀ →
  ∃ C : ℝ, 0 < C ∧ ∀ (σ : ℝ) (ζ : Plane → Plane → Plane)
    (Φ : ℝ → Plane → Plane → ℝ), Phase a₀ a₁ A σ ζ Φ →
  ∀ (s d c : ℝ) (U : Plane →ₗᵢ[ℝ] Plane) (V X : Plane) (f : Plane → ℂ),
  0 < s → s ≤ 1 → 0 < d → d ≤ 1 → c ∈ Set.Icc (0 : ℝ) 1 → MemLp f 2 →
  (∀ v, f v ≠ 0 → ‖v - V‖ ≤ R ∧ |(U (v - V)) 1| ≤ s) →
    (∫ x in {x | Rectangle U X s d x},
      ‖∫ v, Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * Φ c x v : ℝ) : ℂ)) * f v‖ ^ 2) ≤
      C * d * s ^ 3 * ∫ v, ‖f v‖ ^ 2

/-- The one-strip estimate, separated from the elementary total and cell cases. -/
def StripAnalysis : Prop :=
  ∀ (R a₀ a₁ : ℝ) (A M : ℕ → ℝ) (J : ℕ), 1 ≤ R → 0 < a₀ → 0 < J →
  ∃ C : ℝ, 0 < C ∧ ∀ (σ : ℝ) (ζ : Plane → Plane → Plane)
    (Φ : ℝ → Plane → Plane → ℝ), Phase a₀ a₁ A σ ζ Φ →
  ∀ (s ρ c₀ : ℝ) (U : Plane →ₗᵢ[ℝ] Plane) (V X : Plane) (f : Plane → ℂ),
  0 < s → s ≤ ρ → ρ ≤ 1 → c₀ ∈ Set.Icc (0 : ℝ) 1 → MemLp f 2 →
  (∀ v, f v ≠ 0 → ‖v - V‖ ≤ R * ρ ∧ |(U (v - V)) 1| ≤ s) →
  ∀ (m : ℕ) (c : Fin m → ℝ) (W Y : Fin m → Plane)
    (ψ : Fin m → Plane → ℂ) (χ : Fin m → Fin J),
  (∀ O, c O ∈ Set.Icc (0 : ℝ) 1 ∧ |c O - c₀| ≤ (s / ρ) ^ 2 ∧
    ‖W O - V‖ ≤ R * ρ ∧ Window R M (ψ O) ∧
    Rectangle U X s (s ^ 2 / ρ) (Y O + (c₀ - c O) • W O)) →
  (∀ O O', O ≠ O' → χ O = χ O' → ρ ≤ ‖W O - W O'‖ ∨
    s ^ 2 / ρ ≤ ‖(Y O + (c₀ - c O) • W O) -
      (Y O' + (c₀ - c O') • W O')‖) →
  (∑ O, ‖test Φ s ρ (c O) (W O) (Y O) (ψ O) f‖ ^ 2) ≤
    C * (s / ρ) * ∫ v, ‖f v‖ ^ 2

/-- The discrete conclusion in the frozen obligation. -/
def MovingAnalysis : Prop :=
  ∀ (R a₀ a₁ : ℝ) (A M : ℕ → ℝ) (J : ℕ), 1 ≤ R → 0 < a₀ → 0 < J →
  ∃ C : ℝ, 0 < C ∧ ∀ (σ : ℝ) (ζ : Plane → Plane → Plane)
    (Φ : ℝ → Plane → Plane → ℝ), Phase a₀ a₁ A σ ζ Φ →
  ∀ (s ρ c₀ : ℝ) (U : Plane →ₗᵢ[ℝ] Plane) (V X : Plane) (f : Plane → ℂ) (d : ℕ),
  0 < s → s ≤ ρ → ρ ≤ 1 → c₀ ∈ Set.Icc (0 : ℝ) 1 → d ≤ 2 → MemLp f 2 →
  (∀ v, f v ≠ 0 → ‖v - V‖ ≤ R * ρ ∧
    (d ≠ 0 → |(U (v - V)) 1| ≤ s) ∧ (d = 2 → ‖v - V‖ ≤ s)) →
  ∀ (m : ℕ) (c : Fin m → ℝ) (W Y : Fin m → Plane)
    (ψ : Fin m → Plane → ℂ) (χ : Fin m → Fin J),
  (∀ O, c O ∈ Set.Icc (0 : ℝ) 1 ∧ |c O - c₀| ≤ (s / ρ) ^ 2 ∧
    ‖W O - V‖ ≤ R * ρ ∧ Window R M (ψ O) ∧
    (d ≠ 0 → Rectangle U X (if d = 1 then s else s ^ 2 / ρ) (s ^ 2 / ρ)
      (Y O + (c₀ - c O) • W O))) →
  (∀ O O', O ≠ O' → χ O = χ O' → ρ ≤ ‖W O - W O'‖ ∨
    s ^ 2 / ρ ≤ ‖(Y O + (c₀ - c O) • W O) -
      (Y O' + (c₀ - c O') • W O')‖) →
  (∑ O, ‖test Φ s ρ (c O) (W O) (Y O) (ψ O) f‖ ^ 2) ≤
    C * (s / ρ) ^ d * ∫ v, ‖f v‖ ^ 2

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2
