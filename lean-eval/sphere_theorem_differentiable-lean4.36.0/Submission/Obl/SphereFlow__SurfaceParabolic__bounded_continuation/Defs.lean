import Mathlib

/-!
# Shared chart calculus for `bounded_continuation`

The scalar flow `∂ₜw = k + e^{-2w}(Δw - K₀)` is studied in charts. In a chart with values in a
two-dimensional space `E` with a basis `b`, the Laplace–Beltrami operator of the background metric
has the form

  `lapOp b P Γ f z = ∑ i j, P i j z * (∂ᵢ∂ⱼ f z - ∑ k, Γ i j k z * ∂ₖ f z)`,

where `P` is the inverse metric and `Γ i j k` is the `k`-th component of the Christoffel symbol
`Γ(bᵢ, bⱼ)`. Here `∂ᵥ f = dd f v` is the derivative along the constant vector `v`.

* `CoeffHyp` collects the properties of the coefficients that hold in every chart (smoothness,
  symmetry, positivity, metric compatibility).
* `ChartSol` is the chart form of the evolution equation on `(a, T) × Ω`.
-/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivative of `f` along the constant vector `v`. -/
noncomputable def dd (f : E → ℝ) (v : E) : E → ℝ := fun z => fderiv ℝ f z v

/-- The second-order operator with coefficients `P` and `Γ` in the basis `b`. -/
noncomputable def lapOp (b : Module.Basis (Fin 2) ℝ E) (P : Fin 2 → Fin 2 → E → ℝ)
    (Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ) (f : E → ℝ) (z : E) : ℝ :=
  ∑ i, ∑ j, P i j z * (dd (dd f (b j)) (b i) z - ∑ k, Γ i j k z * dd f (b k) z)

/-- The squared gradient `∑ i j, P i j ∂ᵢf ∂ⱼf`. -/
noncomputable def gradSq (b : Module.Basis (Fin 2) ℝ E) (P : Fin 2 → Fin 2 → E → ℝ) (f : E → ℝ)
    (z : E) : ℝ :=
  ∑ i, ∑ j, P i j z * dd f (b i) z * dd f (b j) z

/-- Properties of chart coefficients on an open set `Ω`: smoothness, symmetry, positivity of the
inverse metric `P`, and metric compatibility `∂ₐPⁱʲ = -∑ c, (Γᵃᶜʲ Pⁱᶜ + Γᵃᶜⁱ Pᶜʲ)`. -/
structure CoeffHyp (b : Module.Basis (Fin 2) ℝ E) (P : Fin 2 → Fin 2 → E → ℝ)
    (Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ) (Ω : Set E) : Prop where
  isOpen : IsOpen Ω
  P_smooth : ∀ i j, ContDiffOn ℝ ∞ (P i j) Ω
  Γ_smooth : ∀ i j k, ContDiffOn ℝ ∞ (Γ i j k) Ω
  P_symm : ∀ i j, ∀ z ∈ Ω, P i j z = P j i z
  Γ_symm : ∀ i j k, ∀ z ∈ Ω, Γ i j k z = Γ j i k z
  P_pos : ∀ z ∈ Ω, ∀ ξ : Fin 2 → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, P i j z * ξ i * ξ j
  compat : ∀ z ∈ Ω, ∀ a i j,
    dd (P i j) (b a) z = -∑ c, (Γ a c j z * P i c z + Γ a c i z * P c j z)

/-- The chart form of the scalar flow: `w` is smooth on `(a, T) × Ω` and
`∂ₜw = k + e^{-2w}(Δw - κ)` there. -/
def ChartSol (b : Module.Basis (Fin 2) ℝ E) (P : Fin 2 → Fin 2 → E → ℝ)
    (Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ) (κ : E → ℝ) (k : ℝ) (Ω : Set E) (a T : ℝ)
    (w : ℝ → E → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun q : ℝ × E => w q.1 q.2) (Ioo a T ×ˢ Ω) ∧
  ∀ t ∈ Ioo a T, ∀ z ∈ Ω,
    HasDerivAt (fun s => w s z) (k + Real.exp (-2 * w t z) * (lapOp b P Γ (w t) z - κ z)) t

end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
