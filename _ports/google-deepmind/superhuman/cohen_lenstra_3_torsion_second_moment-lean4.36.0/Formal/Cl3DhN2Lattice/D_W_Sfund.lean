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
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_valid
import Formal.Cl3DhN2Lattice.D_psi

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

open Classical in
/-- The Archimedean weight `W_{X, T, s, η}(x)` for `X, T : ℝ`, `s : ℕ`, `η : ℝ → ℝ`, and
`x = ![v₁, v₂, t₁, t₂] ∈ ℝ⁴`. With `y, z, D` given by the `Λ₃`-syzygy formulas at `(x, s)`,
it equals `η(D / X) * ψ_T(√D / (2 y)) * ψ_T(√D / (2 z))` when `y > 0`, `z > 0`, and `D > 0`,
and `0` otherwise. -/
def archWeight (X T : ℝ) (s : ℕ) (η : ℝ → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  let y := syzygyY x (s : ℝ)
  let z := syzygyZ x (s : ℝ)
  let D := syzygyD x (s : ℝ)
  if 0 < y ∧ 0 < z ∧ 0 < D then
    η (D / X) * psiT T (Real.sqrt D / (2 * y)) * psiT T (Real.sqrt D / (2 * z))
  else
    0

open Classical in
/-- The fundamental lattice sum
`𝒮_fund(X, T, η) = (1 / 2) ∑_{1 ≤ s < 2 T} ∑_{x ∈ ℤ⁴, (x, s) valid} W_{X, T, s, η}(x)`.
Here `s ∈ Finset.Ico 1 ⌈2 * T⌉₊` is equivalent to `1 ≤ s ∧ (s : ℝ) < 2 * T` by `Nat.lt_ceil`. -/
def Sfund (X T : ℝ) (η : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
    ∑' x : Fin 4 → ℤ,
      if IsFundValid x (s : ℤ) then archWeight X T s η (fun i => (x i : ℝ)) else 0

open Classical in
/-- For a positive integer `D` (in particular a negative fundamental discriminant `-D < -4`) and
an ideal class `c ∈ Cl(K_{-D})`, `Edeg T D c` is the degenerate ideal-pair sum
`E_T^{deg}(-D, c) = ∑_{(𝔞₁, 𝔞₂) ∈ c × c² prim., deg.} ψ_T(√D / (2 N(𝔞₁))) ψ_T(√D / (2 N(𝔞₂)))`. -/
def Edeg (T : ℝ) (D : ℕ) (c : ClassGroup (quadInt D)) : ℝ :=
  ∑' a : Ideal (quadInt D) × Ideal (quadInt D),
    if RepresentsMaxClass D a.1 c ∧ RepresentsMaxClass D a.2 (c ^ 2) ∧
        IsPrimitiveMaxIdeal D a.1 ∧ IsPrimitiveMaxIdeal D a.2 ∧
        IsDegeneratePair D a.1 a.2 then
      psiT T (Real.sqrt (D : ℝ) / (2 * (maxIdealNorm D a.1 : ℝ))) *
        psiT T (Real.sqrt (D : ℝ) / (2 * (maxIdealNorm D a.2 : ℝ)))
    else
      0

end Cl3DhN2Lattice
end
