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
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_syzygy

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

/-- An integer tuple `(x, s) = (v₁, v₂, t₁, t₂, s) ∈ ℤ⁴ × ℤ` (with `x = ![v₁, v₂, t₁, t₂]`)
is *order-valid* (Definition 2.3) if `s ≥ 1`, `v₁ v₂ ≠ 0`, and the rational quantities
`y, z, r, D, u₁, u₂, w₁, w₂ ∈ ℚ` defined by the `Λ₃`-syzygy formulas are integers satisfying:
(1) `y > 0` and `z > 0`;
(2) `D > 4` and `D ≡ 3 (mod 4)` or `D ≡ 4, 8 (mod 16)`;
(3) `u₁ ≡ v₁ D`, `u₂ ≡ v₂ D`, `r ≡ s D`, `w₁ ≡ t₁ D`, `w₂ ≡ t₂ D (mod 2)`
(equivalently `α₁, α₂, γ, β₁, β₂ ∈ 𝒪_{-D}`);
(4) for every prime `p ∣ s`, if `p ∣ D` then `p² ∤ y` and `p² ∤ z`, and if `p ∤ D` then
`β₁ ∉ p 𝒪_{-D}` and `β₂ ∉ p 𝒪_{-D}`. -/
def IsOrderValid (x : Fin 4 → ℤ) (s : ℤ) : Prop :=
  1 ≤ s ∧ x 0 * x 1 ≠ 0 ∧
    ∃ y z r D u₁ u₂ w₁ w₂ : ℤ,
      (y : ℚ) = syzygyY (fun i => (x i : ℚ)) (s : ℚ) ∧
      (z : ℚ) = syzygyZ (fun i => (x i : ℚ)) (s : ℚ) ∧
      (r : ℚ) = syzygyR (fun i => (x i : ℚ)) (s : ℚ) ∧
      (D : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ) ∧
      (u₁ : ℚ) = syzygyU1 (fun i => (x i : ℚ)) (s : ℚ) ∧
      (u₂ : ℚ) = syzygyU2 (fun i => (x i : ℚ)) (s : ℚ) ∧
      (w₁ : ℚ) = syzygyW1 (fun i => (x i : ℚ)) (s : ℚ) ∧
      (w₂ : ℚ) = syzygyW2 (fun i => (x i : ℚ)) (s : ℚ) ∧
      0 < y ∧ 0 < z ∧
      4 < D ∧ (D % 4 = 3 ∨ D % 16 = 4 ∨ D % 16 = 8) ∧
      (2 : ℤ) ∣ u₁ - x 0 * D ∧
      (2 : ℤ) ∣ u₂ - x 1 * D ∧
      (2 : ℤ) ∣ r - s * D ∧
      (2 : ℤ) ∣ w₁ - x 2 * D ∧
      (2 : ℤ) ∣ w₂ - x 3 * D ∧
      ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ s →
        ((p : ℤ) ∣ D → ¬ ((p : ℤ) ^ 2 ∣ y) ∧ ¬ ((p : ℤ) ^ 2 ∣ z)) ∧
        (¬ ((p : ℤ) ∣ D) →
          ¬ ((p : ℤ) ∣ w₁ ∧ (p : ℤ) ∣ x 2 ∧ (2 : ℤ) ∣ w₁ / (p : ℤ) - (x 2 / (p : ℤ)) * D) ∧
          ¬ ((p : ℤ) ∣ w₂ ∧ (p : ℤ) ∣ x 3 ∧ (2 : ℤ) ∣ w₂ / (p : ℤ) - (x 3 / (p : ℤ)) * D))

/-- An integer tuple `(x, s) ∈ ℤ⁴ × ℤ` is *fundamentally valid* (or *valid*, Definition 2.3)
if it is order-valid and `-D` is a negative fundamental discriminant. -/
def IsFundValid (x : Fin 4 → ℤ) (s : ℤ) : Prop :=
  IsOrderValid x s ∧
    ∃ D : ℕ, (D : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ) ∧ IsNegFundDisc D

end Cl3DhN2Lattice
end
