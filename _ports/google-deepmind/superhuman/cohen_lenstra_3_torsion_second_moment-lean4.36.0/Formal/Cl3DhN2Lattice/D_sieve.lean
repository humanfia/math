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
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_mobius_R
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

/-- For `s : ℕ` (used for `s ≥ 1`), the finite set of base primes
`P_base(s) := {2} ∪ {p prime : p ∣ s}`. -/
def basePrimes (s : ℕ) : Finset ℕ :=
  insert 2 s.primeFactors

/-- For `s : ℕ` (used for `s ≥ 1`), the base congruence set
`𝒰_base(s) := {x ∈ ℤ⁴ : ∀ p ∈ P_base(s), x ∈ 𝒰_p(s)}`. -/
def Ubase (s : ℕ) : Set (Fin 4 → ℤ) :=
  {x : Fin 4 → ℤ |
    ∀ (p : ℕ) [Fact p.Prime], p ∈ basePrimes s →
      (fun i => (x i : PadicInt p)) ∈ localValidSet p s}

/-- For `s : ℕ` (used for `s ≥ 1`), the base modulus
`Q_base(s) := ∏_{p ∈ P_base(s)} p^{6 v_p(s) + e_p}`. -/
def Qbase (s : ℕ) : ℕ :=
  ∏ p ∈ basePrimes s, p ^ (6 * padicValNat p s + localExp p)

open Classical in
/-- For `s : ℕ` (used for `s ≥ 1`), the base local density product
`σ_base(s) := ∏_{p ∈ P_base(s)} σ_p(v_p(s))`. -/
def sigmaBase (s : ℕ) : ℝ :=
  ∏ p ∈ basePrimes s,
    if hp : p.Prime then @sigmaLocal p (padicValNat p s) ⟨hp⟩ else 1

open Classical in
/-- The truncated Möbius lattice sum
`𝒮_Mob(X, T, D₁, η) := (1 / 2) ∑_{1 ≤ s < 2 T} ∑_{1 ≤ d ≤ D₁, gcd(d, 2s) = 1} μ(d)
  ∑_{x ∈ 𝒰_base(s), d² ∣ D_num(x)} W_{X, T, s, η}(x)`. -/
def SMob (X T D₁ : ℝ) (η : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
    ∑ d ∈ (Finset.Icc 1 ⌊D₁⌋₊).filter (fun d : ℕ => Nat.Coprime d (2 * s)),
      (ArithmeticFunction.moebius d : ℝ) *
        (∑' x : Fin 4 → ℤ,
          if x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x then
            archWeight X T s η (fun i => (x i : ℝ))
          else
            0)

open Classical in
/-- The medium square-factor sieve error sum
`ℰ_mid(X, T, D₁, η) := ∑_{1 ≤ s < 2 T} ∑_{D₁ < d ≤ D₁², gcd(d, 2s) = 1} μ(d)²
  ∑_{x ∈ 𝒰_base(s), d² ∣ D_num(x)} W_{X, T, s, η}(x)`. -/
def Emid (X T D₁ : ℝ) (η : ℝ → ℝ) : ℝ :=
  ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
    ∑ d ∈ (Finset.Ioc ⌊D₁⌋₊ ⌊D₁ ^ 2⌋₊).filter (fun d : ℕ => Nat.Coprime d (2 * s)),
      (ArithmeticFunction.moebius d : ℝ) ^ 2 *
        (∑' x : Fin 4 → ℤ,
          if x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x then
            archWeight X T s η (fun i => (x i : ℝ))
          else
            0)

open Classical in
/-- The large square-factor sieve error sum
`ℰ_large(X, T, D₁, η) := (1 / 2) ∑_{1 ≤ s < 2 T}
  ∑_{x ∈ 𝒰_base(s), v₁ v₂ ≠ 0, R_-(D, s, D₁) = 1, R_+(D, s, D₁) > 1} W_{X, T, s, η}(x)`,
where `D := D_num(x) / s⁶` (encoded as `Int.toNat (Dnum x / (s : ℤ) ^ 6)`, since `s⁶ ∣ Dnum x` for
`x ∈ Ubase s` and `archWeight` vanishes when `Dnum x ≤ 0`). -/
def Elarge (X T D₁ : ℝ) (η : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
    ∑' x : Fin 4 → ℤ,
      let D : ℕ := Int.toNat (Dnum x / (s : ℤ) ^ 6)
      if x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 ∧
          sqFactorBelow D s D₁ = 1 ∧ 1 < sqFactorAbove D s D₁ then
        archWeight X T s η (fun i => (x i : ℝ))
      else
        0

/-- The threshold constant `X₁ := 8 ^ 400`. -/
def X1 : ℝ := (8 : ℝ) ^ 400

end Cl3DhN2Lattice
end
