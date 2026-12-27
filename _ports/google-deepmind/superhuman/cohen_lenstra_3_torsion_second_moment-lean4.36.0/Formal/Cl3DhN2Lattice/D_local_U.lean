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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

/-- For a prime `p` and natural number `s` (with `k := v_p(s)`), the local valid set
`𝒰_p(s) ⊆ ℤ_p^4` (modeled as `Set (Fin 4 → PadicInt p)` with `x = ![v₁, v₂, t₁, t₂]`),
consisting of tuples whose `ℚ_p`-syzygy quantities satisfy:
(i) `y, z, r, u₁, u₂, w₁, w₂ ∈ ℤ_p` and `D ∈ 𝒟_p`;
(ii) `α₁, α₂, γ, β₁, β₂ ∈ 𝒪_{K_p}`;
(iii) if `v_p(s) ≥ 1`: when `p ∣ D`, `p^2 ∤ y` and `p^2 ∤ z`;
when `p ∤ D`, `β₁ ∉ p 𝒪_{K_p}` and `β₂ ∉ p 𝒪_{K_p}`. -/
def localValidSet (p : ℕ) [Fact p.Prime] (s : ℕ) : Set (Fin 4 → PadicInt p) :=
  {x : Fin 4 → PadicInt p |
    let xQ : Fin 4 → Padic p := fun i => (x i : Padic p)
    let sQ : Padic p := (s : Padic p)
    ∃ (y z r D u₁ u₂ w₁ w₂ : PadicInt p),
      (y : Padic p) = syzygyY xQ sQ ∧
      (z : Padic p) = syzygyZ xQ sQ ∧
      (r : Padic p) = syzygyR xQ sQ ∧
      (D : Padic p) = syzygyD xQ sQ ∧
      (u₁ : Padic p) = syzygyU1 xQ sQ ∧
      (u₂ : Padic p) = syzygyU2 xQ sQ ∧
      (w₁ : Padic p) = syzygyW1 xQ sQ ∧
      (w₂ : Padic p) = syzygyW2 xQ sQ ∧
      D ∈ localFundDisc p ∧
      let α₁ : localQuadAlg p D := ⟨(syzygyAlpha1 xQ sQ).re, (syzygyAlpha1 xQ sQ).im⟩
      let α₂ : localQuadAlg p D := ⟨(syzygyAlpha2 xQ sQ).re, (syzygyAlpha2 xQ sQ).im⟩
      let γ : localQuadAlg p D := ⟨(syzygyGamma xQ sQ).re, (syzygyGamma xQ sQ).im⟩
      let β₁ : localQuadAlg p D := ⟨(syzygyBeta1 xQ sQ).re, (syzygyBeta1 xQ sQ).im⟩
      let β₂ : localQuadAlg p D := ⟨(syzygyBeta2 xQ sQ).re, (syzygyBeta2 xQ sQ).im⟩
      α₁ ∈ localMaxOrderSet p D ∧
      α₂ ∈ localMaxOrderSet p D ∧
      γ ∈ localMaxOrderSet p D ∧
      β₁ ∈ localMaxOrderSet p D ∧
      β₂ ∈ localMaxOrderSet p D ∧
      (1 ≤ padicValNat p s →
        (((p : PadicInt p) ∣ D → ¬ ((p : PadicInt p) ^ 2 ∣ y) ∧ ¬ ((p : PadicInt p) ^ 2 ∣ z)) ∧
         (¬ ((p : PadicInt p) ∣ D) →
           (¬ ∃ ξ ∈ localMaxOrderSet p D, β₁ = (p : localQuadAlg p D) * ξ) ∧
           (¬ ∃ ξ ∈ localMaxOrderSet p D, β₂ = (p : localQuadAlg p D) * ξ))))}

/-- For a prime `p` and `k : ℕ`, the prime-power local valid set `𝒰_{p, k} := 𝒰_p(p^k) ⊆ ℤ_p^4`. -/
abbrev localValidSetPow (p k : ℕ) [Fact p.Prime] : Set (Fin 4 → PadicInt p) :=
  localValidSet p (p ^ k)

/-- The local density `σ_p(k) := μ_p(𝒰_{p, k}) ∈ ℝ` for a prime `p` and `k : ℕ`. -/
def sigmaLocal (p k : ℕ) [Fact p.Prime] : ℝ :=
  (padicMeasPi p 4 (localValidSetPow p k)).toReal

/-- The global singular series Euler product `σ(s) := ∏_p σ_p(v_p(s)) ∈ ℝ` over all primes `p`. -/
def sigmaGlobal (s : ℕ) : ℝ :=
  tprod (fun p : Nat.Primes => @sigmaLocal p.1 (padicValNat p.1 s) ⟨p.2⟩)

end Cl3DhN2Lattice
end
