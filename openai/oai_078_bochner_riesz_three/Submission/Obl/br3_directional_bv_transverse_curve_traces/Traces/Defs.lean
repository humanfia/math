import Mathlib

/-!
# Definitions for one-sided traces along a Lipschitz curve

Written by session x0380 (o104 branch x0380) for o126. The traces are proved directly from order-zero bounds on
directional derivatives (no signed measure is constructed).

Straightened coordinates `(t, τ)`: the bounded field `F` has bounded variation in `τ`.
-/

noncomputable section

namespace Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

/-- The slice-friendly order-zero bound on a closed rectangle: sums of products of `C¹`
functions, bounded by one, differentiated in the second variable. -/
def RectBound (F : ℝ × ℝ → ℝ) (t₁ t₂ τ₁ τ₂ M : ℝ) : Prop :=
  ∀ (n : ℕ) (χ Θ : Fin n → ℝ → ℝ), (∀ k, ContDiff ℝ 1 (χ k)) → (∀ k, ContDiff ℝ 1 (Θ k)) →
    (∀ k, tsupport (χ k) ⊆ Icc t₁ t₂) → (∀ k, tsupport (Θ k) ⊆ Icc τ₁ τ₂) →
    (∀ t τ, |∑ k, χ k t * Θ k τ| ≤ 1) →
    |∫ p : ℝ × ℝ, F p * ∑ k, χ k p.1 * deriv (Θ k) p.2| ≤ M

/-- Averaged limit of `g` at `x` from the right. -/
def RightLim (g : ℝ → ℝ) (x ℓ : ℝ) : Prop :=
  Tendsto (fun r => (1 / r) * ∫ s in x..x + r, |g s - ℓ|) (𝓝[>] 0) (𝓝 0)

/-- Averaged limit of `g` at `x` from the left. -/
def LeftLim (g : ℝ → ℝ) (x ℓ : ℝ) : Prop :=
  Tendsto (fun r => (1 / r) * ∫ s in x - r..x, |g s - ℓ|) (𝓝[>] 0) (𝓝 0)

/-- Normalized deviation from `T` on the cylinder above the graph of `H`. -/
def cylDevUp (F : ℝ × ℝ → ℝ) (H : ℝ → ℝ) (t₀ T r : ℝ) : ℝ :=
  (1 / r ^ 2) * ∫ t in t₀ - r..t₀ + r, ∫ τ in H t..H t + r, |F (t, τ) - T|

/-- Normalized deviation from `T` on the cylinder below the graph of `H`. -/
def cylDevDown (F : ℝ × ℝ → ℝ) (H : ℝ → ℝ) (t₀ T r : ℝ) : ℝ :=
  (1 / r ^ 2) * ∫ t in t₀ - r..t₀ + r, ∫ τ in H t - r..H t, |F (t, τ) - T|

/-- Normalized deviation from `T` on the parallelogram spanned at `(t₀, τ₀)` by the edge
`(a₁, a₂)` (both directions) and the edge `(b₁, b₂)` (one direction). -/
def paraDev (F : ℝ × ℝ → ℝ) (t₀ τ₀ a₁ a₂ b₁ b₂ T r : ℝ) : ℝ :=
  (1 / r ^ 2) * ∫ η in -r..r, ∫ ξ in (0:ℝ)..r,
    |F (t₀ + η * a₁ + ξ * b₁, τ₀ + η * a₂ + ξ * b₂) - T|

/-- Normalized deviation of a field `f` from `y` on the tangent parallelogram at the curve point
`(b₀, u₀)` with tangent direction `(-p, 1)`: `σ = -1` is the side `i < b`, `σ = 1` the side
`i > b`. -/
def sideDev (f : ℝ × ℝ → ℝ) (b₀ u₀ p σ y r : ℝ) : ℝ :=
  (1 / r ^ 2) * ∫ η in -r..r, ∫ ξ in (0:ℝ)..r, |f (b₀ - p * η + σ * ξ, u₀ + η) - y|

/-- `f` has the one-sided strong trace `y` on side `σ` at `(b₀, u₀)`, tangent `(-p, 1)`. -/
def HasSideTrace (f : ℝ × ℝ → ℝ) (b₀ u₀ p σ y : ℝ) : Prop :=
  Tendsto (sideDev f b₀ u₀ p σ y) (𝓝[>] 0) (𝓝 0)

end Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces
