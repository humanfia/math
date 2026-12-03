import Mathlib

/-!
# Bochner–Riesz multipliers in three dimensions (OpenAI math, family 078)

Theorem 1.1 of OpenAI, *Bochner–Riesz Multipliers in Three Dimensions* (September 24, 2026):
the Bochner–Riesz conjecture in `ℝ³`, in its main `L³` form.

Paper's definitions (Introduction): for `f ∈ 𝒮(ℝ³)`,
`f̂(ξ) = ∫ f(x) e^{-2πi x·ξ} dx`, and for `δ > 0`,
`T_δ f(x) = ∫ (1 - |ξ|²)₊^δ f̂(ξ) e^{2πi x·ξ} dξ`.
Here `ℝ³` is `EuclideanSpace ℝ (Fin 3)` with Lebesgue measure, `𝒮(ℝ³)` is Mathlib's
`SchwartzMap` (complex-valued), and `‖·‖_{L³}` is `eLpNorm · 3 volume`.
-/

open MeasureTheory

/-- The Fourier transform `f̂(ξ) = ∫ f(x) e^{-2πi x·ξ} dx` on `ℝ³`. -/
noncomputable def fourierHatR3 (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ x, Complex.exp (-(2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ))) * f x

/-- The Bochner–Riesz operator `T_δ f(x) = ∫ (1 - |ξ|²)₊^δ f̂(ξ) e^{2πi x·ξ} dξ`. -/
noncomputable def bochnerRiesz (δ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ ξ, ((max (1 - ‖ξ‖ ^ 2) 0 ^ δ : ℝ) : ℂ) * fourierHatR3 f ξ *
    Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ))
