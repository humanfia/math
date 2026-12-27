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
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

/-- Rescaled variable `ỹ(V) = V₁² + V₂ T₁` for `V = ![V₁, V₂, T₁, T₂] ∈ ℝ⁴`. -/
def tildeY (V : Fin 4 → ℝ) : ℝ :=
  V 0 ^ 2 + V 1 * V 2

/-- Rescaled variable `z̃(V) = V₂² + V₁ T₂` for `V = ![V₁, V₂, T₁, T₂] ∈ ℝ⁴`. -/
def tildeZ (V : Fin 4 → ℝ) : ℝ :=
  V 1 ^ 2 + V 0 * V 3

/-- Rescaled variable `r̃(V) = T₁ T₂ - V₁ V₂` for `V = ![V₁, V₂, T₁, T₂] ∈ ℝ⁴`. -/
def tildeR (V : Fin 4 → ℝ) : ℝ :=
  V 2 * V 3 - V 0 * V 1

/-- Rescaled variable `D̃(V) = 4 ỹ(V) z̃(V) - r̃(V)²` for `V = ![V₁, V₂, T₁, T₂] ∈ ℝ⁴`. -/
def tildeD (V : Fin 4 → ℝ) : ℝ :=
  4 * tildeY V * tildeZ V - tildeR V ^ 2

open Classical in
/-- The rescaled weight `F_{R, η}(V)` for `R : ℝ`, `η : ℝ → ℝ`, and `V = ![V₁, V₂, T₁, T₂] ∈ ℝ⁴`
(used for real `R > 0`). With `ỹ = tildeY V`, `z̃ = tildeZ V`, and `D̃ = tildeD V`, it equals
`η(D̃) * ψ(R √D̃ / (2 ỹ)) * ψ(R √D̃ / (2 z̃))` when `ỹ > 0`, `z̃ > 0`, and `D̃ > 0`,
and `0` otherwise. -/
def rescaledWeight (R : ℝ) (η : ℝ → ℝ) (V : Fin 4 → ℝ) : ℝ :=
  let y := tildeY V
  let z := tildeZ V
  let D := tildeD V
  if 0 < y ∧ 0 < z ∧ 0 < D then
    η D * psi (R * Real.sqrt D / (2 * y)) * psi (R * Real.sqrt D / (2 * z))
  else
    0

open scoped MeasureTheory in
/-- The fiber integral `I_{X, T, s, η} = ∫_{ℝ⁴} W_{X, T, s, η}(x) dx` for `X, T : ℝ`, `s : ℕ`,
and `η : ℝ → ℝ` (used for real `X, T > 0` and integer `s ≥ 1`). -/
def fiberIntegral (X T : ℝ) (s : ℕ) (η : ℝ → ℝ) : ℝ :=
  ∫ x : Fin 4 → ℝ, archWeight X T s η x

/-- The sharp-cutoff fiber integral `I_{X, T, s} = I_{X, T, s, 𝟏_{(0, 1]}}` for `X, T : ℝ`
and `s : ℕ` (used for real `X, T > 0` and integer `s ≥ 1`). -/
def fiberIntegralOne (X T : ℝ) (s : ℕ) : ℝ :=
  fiberIntegral X T s (Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℝ))

end Cl3DhN2Lattice
end
