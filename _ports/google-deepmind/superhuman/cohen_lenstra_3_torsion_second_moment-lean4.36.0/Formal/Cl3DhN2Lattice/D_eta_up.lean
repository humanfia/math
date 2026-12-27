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

/-- Smooth bump function centered at `3 / 4` with inner radius `1 / 4` and outer radius `1 / 2`. -/
def etaUpBump : ContDiffBump (3 / 4 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Fixed smooth upper dyadic bump function `η_up ∈ C^∞(ℝ)`, satisfying `0 ≤ η_up u ≤ 1` for
all `u : ℝ`, `tsupport η_up = [1 / 4, 5 / 4] ⊆ [1 / 4, 2]`, and `η_up u = 1` for all
`u ∈ [1 / 2, 1]`. -/
def etaUp (u : ℝ) : ℝ :=
  etaUpBump u

end Cl3DhN2Lattice
end
