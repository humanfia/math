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

/-- A positive integer `D` defines a negative discriminant `-D < 0` if `D > 0` and
`D ≡ 0` or `3 (mod 4)`. -/
def IsNegDisc (D : ℕ) : Prop :=
  0 < D ∧ (D % 4 = 0 ∨ D % 4 = 3)

/-- A positive integer `D` defines a negative fundamental discriminant `-D < 0` if either
`D ≡ 3 (mod 4)` is squarefree, or `D = 4 * m` for some squarefree `m` with
`m ≡ 1` or `2 (mod 4)`. -/
def IsNegFundDisc (D : ℕ) : Prop :=
  (D % 4 = 3 ∧ Squarefree D) ∨
    (∃ m : ℕ, D = 4 * m ∧ (m % 4 = 1 ∨ m % 4 = 2) ∧ Squarefree m)

open Classical in
/-- For real `X`, `FMinus X` is the finite set `ℱ⁻(X)` of negative fundamental discriminants
`-D` with `0 < D ≤ X`. -/
def FMinus (X : ℝ) : Finset ℤ :=
  ((Finset.Icc 1 ⌊X⌋₊).filter IsNegFundDisc).image (fun D => -(D : ℤ))

end Cl3DhN2Lattice
end
