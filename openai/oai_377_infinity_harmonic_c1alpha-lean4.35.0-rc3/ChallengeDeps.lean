import Mathlib

/-!
# Interior `C^{1,α}` estimates for infinity-harmonic functions (OpenAI math, family 377)

Theorem 1.1 of OpenAI, *Uniform Interior C^{1,α} Estimates for Infinity-Harmonic Functions*
(October 4, 2026), for every dimension `d ≥ 3`.

Paper's definitions (Introduction): `Δ∞ u = ⟨D²u ∇u, ∇u⟩`. A continuous `u` on an open set `Ω`
is *infinity-harmonic* if every local upper `C²` test `φ` at `z ∈ Ω` (`φ` is `C²` near `z`,
`φ(z) = u(z)` and `u ≤ φ` near `z`) satisfies `Δ∞ φ(z) ≥ 0`, and every local lower test
satisfies `Δ∞ φ(z) ≤ 0`; all tests are included, also when `∇φ(z) = 0`.
`osc_E u = sup_E u - inf_E u`, and `[g]_{C^{0,α}(E)} = sup_{x ≠ y ∈ E} |g(x) - g(y)| / |x - y|^α`.
Here `ℝᵈ = EuclideanSpace ℝ (Fin d)`, `B_r` is `Metric.ball 0 r`, and the bound
`‖∇u‖_{L∞(B_{1/2})} + [∇u]_{C^{0,α}(B_{1/2})} ≤ C osc_{B₁} u` is stated as the two bounds
`|∇u| ≤ C osc` and `|∇u(x) - ∇u(y)| ≤ C osc |x - y|^α` on `B_{1/2}` (equivalent up to the value
of `C`), together with differentiability of `u` on `B_{1/2}`.
-/

/-- The (unnormalized) infinity Laplacian `Δ∞ φ(z) = ⟨D²φ(z) ∇φ(z), ∇φ(z)⟩`. -/
noncomputable def infinityLaplacian {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) z (gradient φ z) (gradient φ z)

/-- `u` is infinity-harmonic (in the viscosity sense) on the open set `Ω`. -/
def IsInfinityHarmonic {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn u Ω ∧ ∀ z ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffAt ℝ 2 φ z →
    φ z = u z →
      ((∀ᶠ y in nhds z, u y ≤ φ y) → 0 ≤ infinityLaplacian φ z) ∧
      ((∀ᶠ y in nhds z, φ y ≤ u y) → infinityLaplacian φ z ≤ 0)
