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
import Formal.Cl3DhN2Lattice.D_psi

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

/-- Smooth incomplete Eisenstein series
`E_{ψ_T}(z) := ψ_T(Im z) + ∑_{m ≥ 1} ∑_{n ∈ ℤ, gcd(m, n) = 1} ψ_T(Im z / |m z + n|²)`
(modeled as a total function in `T : ℝ`, used for real `T > 0`). For `T > 0`, the double sum is
finitely supported and equals the coset sum `∑_{γ ∈ Γ_∞ \ PSL₂(ℤ)} ψ_T(Im (γ z))`. -/
def eisenstein (T : ℝ) (z : UpperHalfPlane) : ℝ :=
  psiT T z.im +
    (∑' m : ℕ, if 1 ≤ m then
      (∑' n : ℤ, if Nat.Coprime m n.natAbs then
        psiT T (z.im / ‖(m : ℂ) * (z : ℂ) + (n : ℂ)‖ ^ 2)
      else 0)
    else 0)

/-- Standard closed fundamental domain
`ℱ := {z = x + i y₀ ∈ ℍ : |x| ≤ 1 / 2, x² + y₀² ≥ 1}` for `PSL₂(ℤ)` in the upper half-plane. -/
def fundDom : Set UpperHalfPlane :=
  {z | |z.re| ≤ 1 / 2 ∧ 1 ≤ z.re ^ 2 + z.im ^ 2}

end Cl3DhN2Lattice
end
