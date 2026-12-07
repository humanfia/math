import Mathlib
import ChallengeDeps

/-!
# Shared definitions for the finite-lifetime argument

The proof is the scalar maximum principle: under Ricci flow the scalar curvature satisfies
`∂ₜ S = Δ S + 2 |Ric|²`, so its spatial minimum blows up in finite time.

* Abstract curvature formulas over a commutative `ℝ`-algebra `R` with operators
  `d : Fin n → R → R` (partial derivatives). They are instantiated with real functions
  (and their germs) and partial derivatives in coordinates.
* `pd s v f`: partial derivative of `f` within `s` in direction `v`.
* `invMat`: pointwise inverse matrix.
* `frameMap`, `coordMetric`, `coordMetric1`: the metric expressed in the chart and tangent
  trivialization at a base point.
* `ricInt`, `scalInt`: the Ricci form and scalar curvature of a curvature tensor.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

section Abstract

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

/-- Christoffel symbols of the first kind, `K i j k = ⟪∇_{∂ᵢ} ∂ⱼ, ∂ₖ⟫`. -/
noncomputable def chrisK (d : Fin n → R → R) (g : Fin n → Fin n → R) (i j k : Fin n) : R :=
  (1 / 2 : ℝ) • (d i (g j k) + d j (g i k) - d k (g i j))

/-- Christoffel symbols of the second kind, `Γᵏᵢⱼ = Σₗ Pᵏˡ Kᵢⱼₗ`. -/
noncomputable def christ (d : Fin n → R → R) (g P : Fin n → Fin n → R) (k i j : Fin n) : R :=
  ∑ l, P k l * chrisK d g i j l

/-- The Riemann tensor with all indices down, `riemLow i j k l = ⟪R(∂ᵢ, ∂ⱼ) ∂ₖ, ∂ₗ⟫` where
`R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X,Y]} Z`. -/
noncomputable def riemLow (d : Fin n → R → R) (g P : Fin n → Fin n → R) (i j k l : Fin n) : R :=
  d i (chrisK d g j k l) - d j (chrisK d g i k l)
    - ∑ a, ∑ b, P a b * chrisK d g j k a * chrisK d g i l b
    + ∑ a, ∑ b, P a b * chrisK d g i k a * chrisK d g j l b

/-- The Ricci tensor `Ric(∂ⱼ, ∂ₖ) = tr (u ↦ R(u, ∂ⱼ) ∂ₖ)`. -/
noncomputable def ricci (d : Fin n → R → R) (g P : Fin n → Fin n → R) (j k : Fin n) : R :=
  ∑ i, ∑ l, P i l * riemLow d g P i j k l

/-- The scalar curvature. -/
noncomputable def scal (d : Fin n → R → R) (g P : Fin n → Fin n → R) : R :=
  ∑ j, ∑ k, P j k * ricci d g P j k

/-- The Laplace–Beltrami operator `Δ f = Pⁱʲ (∂ᵢ ∂ⱼ f - Γᵏᵢⱼ ∂ₖ f)`. -/
noncomputable def lap (d : Fin n → R → R) (g P : Fin n → Fin n → R) (f : R) : R :=
  ∑ i, ∑ j, P i j * (d i (d j f) - ∑ k, christ d g P k i j * d k f)

/-- The squared norm of the Ricci tensor. -/
noncomputable def ricSq (d : Fin n → R → R) (g P : Fin n → Fin n → R) : R :=
  ∑ i, ∑ j, ∑ a, ∑ b, P i a * P j b * ricci d g P i j * ricci d g P a b

end Abstract

section Concrete

/-- Partial derivative of `f` within `s` in the direction `v`. -/
noncomputable def pd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Set F) (v : F) (f : F → ℝ) : F → ℝ :=
  fun p => fderivWithin ℝ f s p v

/-- Pointwise inverse of a matrix of functions. -/
noncomputable def invMat {X : Type*} {n : ℕ} (g : Fin n → Fin n → X → ℝ) :
    Fin n → Fin n → X → ℝ :=
  fun i j x => (Matrix.of fun a b => g a b x)⁻¹ i j

end Concrete

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- The inverse of the tangent-bundle trivialization at `x₀`, at the point `q`: the coordinate
frame of the chart at `x₀`. -/
noncomputable def frameMap (x₀ q : M) : E →L[ℝ] TangentSpace I q :=
  (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL ℝ q

/-- A metric written in the chart at `x₀`: `coordMetric1 g x₀ y u v = g(τ u, τ v)` at
`q = φ⁻¹ y`, with `τ = frameMap I x₀ q`. -/
noncomputable def coordMetric1 (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (x₀ : M) (y u v : E) : ℝ :=
  g.inner ((extChartAt I x₀).symm y) (frameMap I x₀ ((extChartAt I x₀).symm y) u)
    (frameMap I x₀ ((extChartAt I x₀).symm y) v)

/-- A time-dependent metric written in the chart at `x₀`, as a function of `(t, y)`. -/
noncomputable def coordMetric (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (x₀ : M) (p : ℝ × E) (u v : E) : ℝ :=
  coordMetric1 (g p.1) x₀ p.2 u v

theorem mem_baseSet_of_mem_chart {x₀ q : M} (hq : q ∈ (chartAt H x₀).source) :
    q ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet := by
  rwa [TangentBundle.trivializationAt_baseSet]

/-- The coordinate frame of the chart at `x₀`, at a point `q` of its domain, as a basis of
`E = T_q M`. -/
noncomputable def frameBasis {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (x₀ q : M)
    (hq : q ∈ (chartAt H x₀).source) : Module.Basis (Fin n) ℝ E :=
  b.map ((trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearEquivAt ℝ q
    (mem_baseSet_of_mem_chart hq)).symm.toLinearEquiv

theorem frameBasis_apply {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (x₀ q : M)
    (hq : q ∈ (chartAt H x₀).source) (i : Fin n) :
    frameBasis (I := I) b x₀ q hq i = frameMap I x₀ q (b i) := by
  simp only [frameBasis, frameMap]
  rw [← (trivializationAt E (TangentSpace I : M → Type _) x₀).symm_continuousLinearEquivAt_eq
    (mem_baseSet_of_mem_chart hq)]
  rfl

/-- The Ricci form of a curvature tensor: `ricInt R x v w = tr (u ↦ R x u v w)`. -/
noncomputable def ricInt (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M) (v w : E) : ℝ :=
  LinearMap.trace ℝ E (((R x).flip v).flip w)

/-- The trace of a bilinear form `B` with respect to a bilinear form `G`, computed in a basis. -/
noncomputable def traceForm {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (G : E → E → ℝ) (B : E → E → ℝ) : ℝ :=
  ∑ i, ∑ j, (Matrix.of fun a c => G (b a) (b c))⁻¹ i j * B (b i) (b j)

end Manifold

end Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
