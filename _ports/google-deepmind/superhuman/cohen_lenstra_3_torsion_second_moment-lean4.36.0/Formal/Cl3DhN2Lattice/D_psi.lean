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

/-- Smooth bump function on `ℝ` centered at `5 / 4`, equal to `1` on `[1, 3 / 2]` and with
topological support `[3 / 4, 7 / 4] ⊂ (1 / 2, 2)`. -/
def psiBump : ContDiffBump (5 / 4 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

open scoped MeasureTheory in
/-- Weighted normalization integral `∫_0^∞ psiBump(u) u⁻² du`. -/
def psiNormConst : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), psiBump u / u ^ 2

/-- Fixed nonnegative smooth test function `ψ ∈ C_c^∞((1 / 2, 2))` constructed from `psiBump` and
normalized so that `∫_0^∞ ψ(u) u⁻² du = π / 3`. -/
def psi (u : ℝ) : ℝ :=
  (Real.pi / (3 * psiNormConst)) * psiBump u

/-- Rescaled smooth test function `ψ_T(u) := T⁻¹ ψ(T u)` (modeled as a total function on `ℝ × ℝ`,
used for real `T > 0`). -/
def psiT (T u : ℝ) : ℝ :=
  T⁻¹ * psi (T * u)

end Cl3DhN2Lattice
end
