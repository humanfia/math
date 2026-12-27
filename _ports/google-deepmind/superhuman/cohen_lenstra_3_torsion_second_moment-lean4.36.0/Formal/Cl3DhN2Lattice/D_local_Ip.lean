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
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_local_U

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

/-- For each prime `p`, the normalization factor `c_p ∈ ℝ`: `c_2 = 2` and `c_p = 1` for `p ≥ 3`. -/
def localCp (p : ℕ) : ℝ :=
  if p = 2 then 2 else 1

/-- The `ℝ≥0∞`-valued normalization factor `c_p`: `c_2 = 2` and `c_p = 1` for `p ≥ 3`. -/
def localCpENN (p : ℕ) : ENNReal :=
  if p = 2 then 2 else 1

/-- For a prime `p` and `k : ℕ`, the nonsingular open subset
`𝒰_{p, k}^∘ := {x = (v₁, v₂, t₁, t₂) ∈ 𝒰_{p, k} : v₁ v₂ y z D u₁ ≠ 0}` of `ℤ_p^4`,
where `y, z, D, u₁` are the `ℚ_p`-syzygy quantities at `(x, p^k)`. -/
def localValidOpen (p k : ℕ) [Fact p.Prime] : Set (Fin 4 → PadicInt p) :=
  {x ∈ localValidSetPow p k |
    let xQ : Fin 4 → Padic p := fun i => (x i : Padic p)
    let sQ : Padic p := ((p ^ k : ℕ) : Padic p)
    xQ 0 * xQ 1 * syzygyY xQ sQ * syzygyZ xQ sQ * syzygyD xQ sQ * syzygyU1 xQ sQ ≠ 0}

/-- For a prime `p` and `k : ℕ`, the element `y₀(p, k) ∈ ℤ_p`:
`y₀(2, k) = 2^k` and `y₀(p, k) = (1 / 2) p^k` for odd primes `p ≥ 3`. -/
def localY0 (p k : ℕ) [Fact p.Prime] : PadicInt p :=
  if p = 2 then
    (2 : PadicInt p) ^ k
  else
    Ring.inverse (2 : PadicInt p) * (p : PadicInt p) ^ k

/-- For a prime `p`, `k : ℕ`, and `D, x₀ ∈ ℤ_p` (used for `D ∈ 𝒟_p`), the element
`γ_{p, k, D}(x₀) := x₀ + y₀(p, k) ω_D ∈ 𝒪_{K_p}`. -/
def localGamma (p k : ℕ) [Fact p.Prime] (D x₀ : PadicInt p) : localMaxOrder p D :=
  ⟨x₀, localY0 p k⟩

/-- For a prime `p`, `k : ℕ`, and `D, x₀ ∈ ℤ_p` (used for `D ∈ 𝒟_p`), the trace parameter
`r_{p, k, D}(x₀) ∈ ℤ_p`: `2 x₀ + 2^k` if `p = 2` and `D ≡ 3 (mod 4)`, and `2 x₀` otherwise
(so that `γ_{p, k, D}(x₀) = (r_{p, k, D}(x₀) + p^k √(-D)) / 2` in `K_p`). -/
def localR (p k : ℕ) [Fact p.Prime] (D x₀ : PadicInt p) : PadicInt p :=
  open Classical in
  if p = 2 then
    if ∃ m : PadicInt p, D = 3 + 4 * m then
      2 * x₀ + (2 : PadicInt p) ^ k
    else
      2 * x₀
  else
    2 * x₀

/-- Conjugation on `𝒪_{K_p}`: for `z = x₁ + y₁ ω_D`,
`localOrderConj p D z = (x₁ + τ_D y₁) - y₁ ω_D`, matching `localQuadConj` under
`localOrderToAlg p D`. -/
def localOrderConj (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (z : localMaxOrder p D) : localMaxOrder p D :=
  ⟨z.re + localOrderTraceCoeff p D * z.im, -z.im⟩

/-- The `ℤ_p`-valued norm on `𝒪_{K_p}`: for `z = x₁ + y₁ ω_D`,
`localOrderNorm p D z = x₁^2 + τ_D x₁ y₁ + ν_D y₁^2`, satisfying
`algebraMap (PadicInt p) (localMaxOrder p D) (localOrderNorm p D z) = z * localOrderConj p D z`
and matching `localQuadNorm` under `localOrderToAlg p D` for `D ∈ 𝒟_p`. -/
def localOrderNorm (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (z : localMaxOrder p D) : PadicInt p :=
  z.re ^ 2 + localOrderTraceCoeff p D * z.re * z.im +
    localOrderNormCoeff p D * z.im ^ 2

/-- For a prime `p`, `k : ℕ`, `D ∈ ℤ_p` (used for `D ∈ 𝒟_p`), `γ ∈ 𝒪_{K_p}`, and `y, z ∈ ℤ_p`,
the fiber subset `S_{D, γ, y, z}^{(k)} ⊆ 𝒪_{K_p}` consisting of all `α₁ ∈ 𝒪_{K_p}` for which
there exist `α₂, β₁, β₂ ∈ 𝒪_{K_p}` satisfying `y α₂ = conj(α₁) γ`, `z β₁ = α₁ γ`, and
`y^2 β₂ = conj(α₁) γ^2`, and additionally (when `k ≥ 1`):
- if `p ∣ D`, then `p^2 ∤ y` and `p^2 ∤ z`;
- if `p ∤ D`, then `β₁ ∉ p 𝒪_{K_p}` and `β₂ ∉ p 𝒪_{K_p}`. -/
def localFiberSet (p k : ℕ) [Fact p.Prime] (D : PadicInt p)
    (γ : localMaxOrder p D) (y z : PadicInt p) : Set (localMaxOrder p D) :=
  {α₁ : localMaxOrder p D |
    ∃ α₂ β₁ β₂ : localMaxOrder p D,
      y • α₂ = localOrderConj p D α₁ * γ ∧
      z • β₁ = α₁ * γ ∧
      (y ^ 2) • β₂ = localOrderConj p D α₁ * γ ^ 2 ∧
      (1 ≤ k →
        ((p : PadicInt p) ∣ D →
          ¬ ((p : PadicInt p) ^ 2 ∣ y) ∧ ¬ ((p : PadicInt p) ^ 2 ∣ z)) ∧
        (¬ ((p : PadicInt p) ∣ D) →
          ¬ ((p : localMaxOrder p D) ∣ β₁) ∧ ¬ ((p : localMaxOrder p D) ∣ β₂)))}

/-- The `ℝ≥0∞`-valued inner integral `ℐ_p(D, k)` for a prime `p`, `k : ℕ`, and `D ∈ ℤ_p`
(used for `D ∈ 𝒟_p`):
`ℐ_p(D, k) = ∫_{x₀ ∈ ℤ_p, N(γ) ≠ 0} ∫_{y ∈ ℤ_p \ {0}, y ∣ N(γ)} |y|_p⁻¹ μ_{y^2 z}(S_{D, γ, y, z}^{(k)}) dy dx₀`,
where `γ = γ_{p, k, D}(x₀)` and `z ∈ ℤ_p` is the unique element satisfying `N(γ) = y z`. -/
def localIpENN (p k : ℕ) [Fact p.Prime] (D : PadicInt p) : ENNReal :=
  open Classical in
  MeasureTheory.lintegral
    ((padicMeas p).restrict {x₀ : PadicInt p | localOrderNorm p D (localGamma p k D x₀) ≠ 0})
    (fun x₀ : PadicInt p =>
      let γ : localMaxOrder p D := localGamma p k D x₀
      let Nγ : PadicInt p := localOrderNorm p D γ
      MeasureTheory.lintegral
        ((padicMeas p).restrict {y : PadicInt p | y ≠ 0 ∧ y ∣ Nγ})
        (fun y : PadicInt p =>
          if h : ∃ z : PadicInt p, Nγ = y * z then
            let z : PadicInt p := Classical.choose h
            ENNReal.ofReal (1 / ‖y‖) *
              normFiberMeas p D (y ^ 2 * z) (localFiberSet p k D γ y z)
          else
            0))

/-- The real-valued inner integral `ℐ_p(D, k) ∈ ℝ`, defined as `(localIpENN p k D).toReal`. -/
def localIp (p k : ℕ) [Fact p.Prime] (D : PadicInt p) : ℝ :=
  (localIpENN p k D).toReal

end Cl3DhN2Lattice
end
