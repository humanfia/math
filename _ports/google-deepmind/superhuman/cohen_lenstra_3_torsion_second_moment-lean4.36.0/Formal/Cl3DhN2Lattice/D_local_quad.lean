/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_padic_meas

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

/-- The local quadratic `ℚ_p`-algebra `K_p := ℚ_p[X] / (X^2 + D)`, modeled as
`QuadraticAlgebra (Padic p) (-(D : Padic p)) 0` so `⟨a, b⟩` represents `a + b√(-D)`
with `(√(-D))^2 = -D`. Defined for all `D : ℤ_p` (and used for `D ∈ 𝒟_p`). -/
abbrev localQuadAlg (p : ℕ) [Fact p.Prime] (D : PadicInt p) : Type :=
  QuadraticAlgebra (Padic p) (-(D : Padic p)) 0

/-- The generator `√(-D)` (the image of `X`) in `K_p = ℚ_p[X] / (X^2 + D)`. -/
def localQuadGen (p : ℕ) [Fact p.Prime] (D : PadicInt p) : localQuadAlg p D :=
  ⟨0, 1⟩

/-- Conjugation on `K_p`: `conj (a + b√(-D)) = a - b√(-D)`. -/
def localQuadConj {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (z : localQuadAlg p D) : localQuadAlg p D :=
  ⟨z.re, -z.im⟩

/-- Trace on `K_p`: `Tr (a + b√(-D)) = 2a`. -/
def localQuadTrace {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (z : localQuadAlg p D) : Padic p :=
  2 * z.re

/-- Norm on `K_p`: `N (a + b√(-D)) = a^2 + D b^2`. -/
def localQuadNorm {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (z : localQuadAlg p D) : Padic p :=
  z.re ^ 2 + (D : Padic p) * z.im ^ 2

/-- The integral basis element `ω_D ∈ K_p`:
- `√(-D)` if `p ≥ 3` (i.e. `p ≠ 2`),
- `(1 + √(-D)) / 2` if `p = 2` and `D ≡ 3 (mod 4)`,
- `√(-D / 4) = √(-D) / 2` if `p = 2` and `D ≡ 4, 8 (mod 16)`
  (and as default when `p = 2` and `D ≢ 3 (mod 4)`). -/
def localOmega (p : ℕ) [Fact p.Prime] (D : PadicInt p) : localQuadAlg p D :=
  open Classical in
  if p = 2 then
    if ∃ k : PadicInt p, D = 3 + 4 * k then
      ⟨1 / 2, 1 / 2⟩
    else
      ⟨0, 1 / 2⟩
  else
    ⟨0, 1⟩

/-- The trace coefficient `τ_D ∈ ℤ_p` in `ω_D^2 - τ_D ω_D + ν_D = 0`:
`1` if `p = 2` and `D ≡ 3 (mod 4)`, and `0` otherwise. -/
def localOrderTraceCoeff (p : ℕ) [Fact p.Prime] (D : PadicInt p) : PadicInt p :=
  open Classical in
  if p = 2 then
    if ∃ k : PadicInt p, D = 3 + 4 * k then 1 else 0
  else
    0

/-- The norm coefficient `ν_D ∈ ℤ_p` in `ω_D^2 - τ_D ω_D + ν_D = 0`:
`D` if `p ≥ 3`, `(D + 1) / 4` if `p = 2` and `D ≡ 3 (mod 4)`, and `D / 4` if
`p = 2` and `4 ∣ D` (covering `D ≡ 4, 8 (mod 16)`), with default `0` outside `𝒟_2`. -/
def localOrderNormCoeff (p : ℕ) [Fact p.Prime] (D : PadicInt p) : PadicInt p :=
  open Classical in
  if p = 2 then
    if h : ∃ k : PadicInt p, D = 3 + 4 * k then
      Classical.choose h + 1
    else if h4 : ∃ k : PadicInt p, D = 4 * k then
      Classical.choose h4
    else
      0
  else
    D

/-- The maximal `ℤ_p`-order `𝒪_{K_p} = ℤ_p ⊕ ℤ_p ω_D` (for `D ∈ 𝒟_p`), modeled as
`QuadraticAlgebra (PadicInt p) (-ν_D) τ_D` so `⟨x₁, y₁⟩` represents `x₁ + y₁ ω_D`
with `ω_D^2 = -ν_D + τ_D ω_D`. -/
abbrev localMaxOrder (p : ℕ) [Fact p.Prime] (D : PadicInt p) : Type :=
  QuadraticAlgebra (PadicInt p) (-(localOrderNormCoeff p D)) (localOrderTraceCoeff p D)

/-- The canonical map `𝒪_{K_p} → K_p` sending `⟨x₁, y₁⟩` to `x₁ + y₁ ω_D`.
For `D ∈ 𝒟_p`, this is an injective `ℤ_p`-algebra embedding onto `ℤ_p ⊕ ℤ_p ω_D ⊆ K_p`
compatible with conjugation, trace, and norm. -/
def localOrderToAlg (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (z : localMaxOrder p D) : localQuadAlg p D :=
  algebraMap (Padic p) (localQuadAlg p D) (z.re : Padic p) +
    algebraMap (Padic p) (localQuadAlg p D) (z.im : Padic p) * localOmega p D

/-- The maximal order `𝒪_{K_p} = ℤ_p ⊕ ℤ_p ω_D` viewed as a subset of `K_p`. -/
def localMaxOrderSet (p : ℕ) [Fact p.Prime] (D : PadicInt p) : Set (localQuadAlg p D) :=
  Set.range (localOrderToAlg p D)

/-- Identification of `ℤ_p^2` (modeled as `Fin 2 → ℤ_p`) with `𝒪_{K_p}` via
`![x₁, y₁] ↦ x₁ + y₁ ω_D`. -/
def localOrderEquiv (p : ℕ) [Fact p.Prime] (D : PadicInt p) :
    (Fin 2 → PadicInt p) ≃ₗ[PadicInt p] localMaxOrder p D where
  toFun v := ⟨v 0, v 1⟩
  invFun z := ![z.re, z.im]
  left_inv v := funext fun
    | ⟨0, _⟩ => by simp
    | ⟨1, _⟩ => by simp
    | ⟨n + 2, hi⟩ => absurd hi (Nat.not_lt.mpr (Nat.le_add_left 2 n))
  right_inv _ := by
    ext <;> simp
  map_add' _ _ := by
    ext <;> simp
  map_smul' _ _ := by
    ext <;> simp

/-- Product Borel measurable structure on `QuadraticAlgebra (PadicInt p) a b`
(in particular on `𝒪_{K_p}`), pulled back from `Fin 2 → ℤ_p` along `z ↦ ![z.re, z.im]`. -/
instance (priority := low) instMeasurableSpaceQuadraticAlgebraPadicInt
    (p : ℕ) [Fact p.Prime] (a b : PadicInt p) :
    MeasurableSpace (QuadraticAlgebra (PadicInt p) a b) :=
  MeasurableSpace.comap (fun z : QuadraticAlgebra (PadicInt p) a b => ![z.re, z.im])
    (inferInstance : MeasurableSpace (Fin 2 → PadicInt p))

/-- The normalized additive Haar measure `μ_p` on `𝒪_{K_p}`, obtained by transferring
the product measure `padicMeasPi p 2` on `ℤ_p^2` via `(x₁, y₁) ↦ x₁ + y₁ ω_D`. -/
def localOrderMeas (p : ℕ) [Fact p.Prime] (D : PadicInt p) :
    MeasureTheory.Measure (localMaxOrder p D) :=
  MeasureTheory.Measure.map (localOrderEquiv p D) (padicMeasPi p 2)

instance instIsProbabilityMeasureLocalOrderMeas (p : ℕ) [Fact p.Prime] (D : PadicInt p) :
    MeasureTheory.IsProbabilityMeasure (localOrderMeas p D) := by
  refine ⟨?_⟩
  have hmeas : Measurable (localOrderEquiv p D) := by
    rintro _ ⟨t, ht, rfl⟩
    have hpre : (localOrderEquiv p D) ⁻¹'
        ((fun z : localMaxOrder p D => ![z.re, z.im]) ⁻¹' t) = t := by
      ext v
      change (localOrderEquiv p D).symm (localOrderEquiv p D v) ∈ t ↔ v ∈ t
      rw [LinearEquiv.symm_apply_apply]
    rw [hpre]
    exact ht
  rw [localOrderMeas, MeasureTheory.Measure.map_apply hmeas MeasurableSet.univ,
    Set.preimage_univ, MeasureTheory.measure_univ]

/-- `D ∈ 𝒟_p` is *inert* if (`p ≥ 3` and `-D` is a nonsquare mod `p`) or
(`p = 2` and `D ≡ 3 (mod 8)`). Automatically implies `D ∈ localFundDisc p`. -/
def IsLocalQuadInert (p : ℕ) [Fact p.Prime] (D : PadicInt p) : Prop :=
  if p = 2 then
    ∃ k : PadicInt p, D = 3 + 8 * k
  else
    ¬ (∃ x : PadicInt p, (p : PadicInt p) ∣ x ^ 2 + D)

/-- `D ∈ 𝒟_p` is *split* if (`p ≥ 3`, `p ∤ D`, and `-D` is a square mod `p`) or
(`p = 2` and `D ≡ 7 (mod 8)`). Automatically implies `D ∈ localFundDisc p`. -/
def IsLocalQuadSplit (p : ℕ) [Fact p.Prime] (D : PadicInt p) : Prop :=
  if p = 2 then
    ∃ k : PadicInt p, D = 7 + 8 * k
  else
    ¬ ((p : PadicInt p) ∣ D) ∧ (∃ x : PadicInt p, (p : PadicInt p) ∣ x ^ 2 + D)

/-- `D ∈ 𝒟_p` is *ramified* if (`p ≥ 3` and `p ∥ D`) or
(`p = 2` and `D ≡ 4, 8 (mod 16)`). Automatically implies `D ∈ localFundDisc p`. -/
def IsLocalQuadRamified (p : ℕ) [Fact p.Prime] (D : PadicInt p) : Prop :=
  if p = 2 then
    (∃ k : PadicInt p, D = 4 + 16 * k) ∨ (∃ k : PadicInt p, D = 8 + 16 * k)
  else
    (p : PadicInt p) ∣ D ∧ ¬ ((p : PadicInt p) ^ 2 ∣ D)

/-- The `ℝ≥0∞`-valued norm-fiber measure `μ_M(S)` for `S ⊆ 𝒪_{K_p}` and `M ∈ ℤ_p`:
`μ_M(S) = ∫_{ℤ_p} ∑_{x₁ ∈ ℤ_p, u₁ ≠ 0, x₁ + y₁ ω_D ∈ S, N(x₁ + y₁ ω_D) = M} |u₁|_p⁻¹ dy₁`,
where `u₁ = Tr(x₁ + y₁ ω_D)`. -/
def normFiberMeas (p : ℕ) [Fact p.Prime] (D : PadicInt p) (M : PadicInt p)
    (S : Set (localMaxOrder p D)) : ENNReal :=
  open Classical in
  MeasureTheory.lintegral (padicMeas p) (fun y₁ : PadicInt p =>
    tsum (fun x₁ : PadicInt p =>
      let α : localMaxOrder p D := ⟨x₁, y₁⟩
      let z : localQuadAlg p D := localOrderToAlg p D α
      let u₁ : Padic p := localQuadTrace z
      if u₁ ≠ 0 ∧ α ∈ S ∧ localQuadNorm z = (M : Padic p) then
        ENNReal.ofReal (1 / ‖u₁‖)
      else
        0))

end Cl3DhN2Lattice
end
