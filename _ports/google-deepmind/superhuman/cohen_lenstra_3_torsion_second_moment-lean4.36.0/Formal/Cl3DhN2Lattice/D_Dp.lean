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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

/-- For each prime `p`, the local `p`-adic fundamental-discriminant subset `𝒟_p ⊂ ℤ_p`:
`𝒟_2 = {D ∈ ℤ_2 : D ≡ 3 (mod 4) or D ≡ 4, 8 (mod 16)}` and
`𝒟_p = {D ∈ ℤ_p : p^2 ∤ D}` for odd primes `p ≥ 3`. -/
def localFundDisc (p : ℕ) [Fact p.Prime] : Set (PadicInt p) :=
  if p = 2 then
    {D : PadicInt p |
      (∃ k : PadicInt p, D = 3 + 4 * k) ∨
      (∃ k : PadicInt p, D = 4 + 16 * k) ∨
      (∃ k : PadicInt p, D = 8 + 16 * k)}
  else
    {D : PadicInt p | ¬ ((p : PadicInt p) ^ 2 ∣ D)}

/-- The local modulus exponent `e_p`: `e_2 = 4` and `e_p = 2` for odd primes `p ≥ 3`. -/
def localExp (p : ℕ) : ℕ :=
  if p = 2 then 4 else 2

end Cl3DhN2Lattice
end
