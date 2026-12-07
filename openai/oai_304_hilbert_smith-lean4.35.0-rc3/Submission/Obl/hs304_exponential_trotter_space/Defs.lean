import Mathlib

/-!
# Shared definitions for the Trotter construction (o056)

Curves are plain functions `φ : ℝ → G`; a continuous one-parameter subgroup
`p : ContinuousMonoidHom (Multiplicative ℝ) G` is used through
`fun t => p (Multiplicative.ofAdd t)`.

The `...Statement` propositions below record the analytic estimates the
construction uses, so that the analytic part and the algebra/topology part can
be developed independently and joined at the end.
-/

namespace Submission.Obl.hs304_exponential_trotter_space

variable {G : Type*} [Group G]

/-- `φ` is a homomorphism from `(ℝ, +)` to `G`. -/
def OneParam (φ : ℝ → G) : Prop :=
  ∀ s t : ℝ, φ (s + t) = φ s * φ t

/-- A linear speed bound `l (φ t) ≤ L |t|`. -/
def SpeedLE (l : GroupNorm G) (φ : ℝ → G) (L : ℝ) : Prop :=
  ∀ t : ℝ, l (φ t) ≤ L * |t|

/-- The Trotter approximant `(φ (t/n) ψ (t/n))^n`. -/
noncomputable def trotter (φ ψ : ℝ → G) (t : ℝ) (n : ℕ) : G :=
  (φ (t / n) * ψ (t / n)) ^ n

/-- The quadratic commutator estimate of a gauge. -/
def CommEstimate (l : GroupNorm G) (R C : ℝ) : Prop :=
  ∀ x y : G, l x < R → l y < R → l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y

/-- The escape estimate of a gauge. -/
def EscapeEstimate (l : GroupNorm G) (R C : ℝ) : Prop :=
  ∀ (x : G) (n : ℕ), (∀ i : ℕ, i ≤ n → l (x ^ i) < R) → (n : ℝ) * l x ≤ C * l (x ^ n)

/-- (A1) Trotter approximants along multiples are uniformly Cauchy, for curves with a
common speed bound and bounded times. -/
def TrotterCauchyStatement (l : GroupNorm G) : Prop :=
  ∀ L τ : ℝ, ∃ K : ℝ, ∃ N₀ : ℕ, ∀ φ ψ : ℝ → G, OneParam φ → OneParam ψ →
    SpeedLE l φ L → SpeedLE l ψ L →
    ∀ t : ℝ, |t| ≤ τ → ∀ n m : ℕ, N₀ ≤ n → 0 < n → 0 < m →
      l ((trotter φ ψ t n)⁻¹ * trotter φ ψ t (n * m)) ≤ K / n

/-- (A2) Trotter approximants are quadratically close to the plain product. -/
def TrotterTangentStatement (l : GroupNorm G) : Prop :=
  ∀ L : ℝ, ∃ K τ₀ : ℝ, 0 < τ₀ ∧ ∀ φ ψ : ℝ → G, OneParam φ → OneParam ψ →
    SpeedLE l φ L → SpeedLE l ψ L →
    ∀ t : ℝ, |t| ≤ τ₀ → ∀ n : ℕ, 0 < n →
      l ((trotter φ ψ t n)⁻¹ * (φ t * ψ t)) ≤ K * t ^ 2

/-- (A3) Two one-parameter subgroups which agree to second order at `0` are equal. -/
def EqOfTangentStatement (l : GroupNorm G) : Prop :=
  ∀ θ θ' : ℝ → G, OneParam θ → OneParam θ' → ∀ L : ℝ, SpeedLE l θ' L →
    ∀ M s₀ : ℝ, 0 < s₀ → (∀ s : ℝ, |s| ≤ s₀ → l ((θ s)⁻¹ * θ' s) ≤ M * s ^ 2) → θ = θ'

end Submission.Obl.hs304_exponential_trotter_space
