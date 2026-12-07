import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Vocabulary for `periodic_access_height_normalization`

Abbreviations for the conjunctions of the frozen statement: the simple parabolic data
`Data c z`, the normalized attracting coordinate `Att c z Φ U`, the normalized repelling
parametrization `Rep c z Ψ R` and the periodic escaping access `Access c z γ`. Each is
literally the conjunction written in the frozen type, so the frozen type unfolds to them.
-/

open Filter Topology Set Function
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.periodic_access_height_normalization

/-- The simple parabolic data of the frozen statement. -/
def Data (c z : ℂ) : Prop :=
  Complex.im (c ^ 3) ≠ 0 ∧ Injective (fun n : ℕ => (Tantibar c)^[n] 0) ∧
    (Tantibar c)^[5] z = z ∧ (∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z) ∧
    deriv ((Tantibar c)^[10]) z = 1 ∧ deriv (deriv ((Tantibar c)^[10])) z ≠ 0 ∧
    Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)

/-- A normalized attracting Fatou coordinate `Φ` on `U`, holding the critical orbit's tail. -/
def Att (c z : ℂ) (Φ : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ IsPreconnected U ∧ MapsTo ((Tantibar c)^[5]) U U ∧
    (∀ w ∈ U, Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)) ∧
    DifferentiableOn ℂ Φ U ∧ InjOn Φ U ∧
    (∀ w ∈ U, Φ ((Tantibar c)^[5] w) = starRingEnd ℂ (Φ w) + 1 / 2) ∧
    (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧
    (∀ᶠ n : ℕ in atTop, (Tantibar c)^[10 * n] c ∈ U)

/-- A normalized repelling parametrization `Ψ` on the half-plane `Re ξ < -R`. -/
def Rep (c z : ℂ) (Ψ : ℂ → ℂ) (R : ℝ) : Prop :=
  DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧
    (∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧
    Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z)

/-- A periodic escaping access `γ` landing at `z`. -/
def Access (c z : ℂ) (γ : ℝ → ℂ) : Prop :=
  Continuous γ ∧ Injective γ ∧ Tendsto γ atBot (𝓝 z) ∧
    (∀ s : ℝ, (Tantibar c)^[10] (γ s) = γ (s + 1)) ∧
    (∀ s : ℝ, ¬ (∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] (γ s)‖ ≤ M)) ∧
    (∀ s t : ℝ, γ s ≠ (Tantibar c)^[5] (γ t))

/-- The height conclusion of the frozen statement for one coordinate pair. -/
def HeightBound (c z : ℂ) (γ : ℝ → ℂ) (Φ Ψ : ℂ → ℂ) (R : ℝ) : Prop :=
  ∃ t : ℝ, (∀ᶠ n : ℕ in atTop, (Φ ((Tantibar c)^[10 * n] c)).im = t) ∧
    ∀ a : ℝ, ∃ (q : ℝ) (ξ : ℂ), q < a ∧ ξ.re < -R - 2 ∧ Ψ ξ = γ q ∧ |t| ≤ |ξ.im|

end Submission.Obl.periodic_access_height_normalization
