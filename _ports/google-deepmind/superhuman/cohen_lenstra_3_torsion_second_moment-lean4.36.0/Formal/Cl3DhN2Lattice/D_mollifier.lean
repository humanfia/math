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

/-- Smooth bump function on `ℝ` centered at `0` with inner radius `1/8` and outer radius `1/4`. -/
noncomputable def rhoBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Fixed nonnegative smooth mollifier `ρ ∈ C_c^∞((-1/2, 1/2))` normalized to have integral `1`. -/
noncomputable def dyadicMollifier (t : ℝ) : ℝ :=
  (∫ w : ℝ, rhoBump w)⁻¹ * rhoBump t

/-- The `L^1` derivative-norm sequence `B_j := ∫_ℝ |ρ^{(j)}(w)| dw` for `j ≥ 0`. -/
noncomputable def mollifierBound (j : ℕ) : ℝ :=
  ∫ w : ℝ, |iteratedDeriv j dyadicMollifier w|

/-- Rescaled mollifier `ρ_{ε₀}(t) := ε₀⁻¹ ρ(t / ε₀)`. -/
noncomputable def rhoScaled (ε₀ t : ℝ) : ℝ :=
  ε₀⁻¹ * dyadicMollifier (t / ε₀)

/-- Lower smooth dyadic bracketing weight `η_-(ε₀, u)`. -/
noncomputable def etaMinus (ε₀ u : ℝ) : ℝ :=
  ∫ y in (1 / 2 + ε₀ / 2)..(1 - ε₀ / 2), rhoScaled ε₀ (u - y)

/-- Upper smooth dyadic bracketing weight `η_+(ε₀, u)`. -/
noncomputable def etaPlus (ε₀ u : ℝ) : ℝ :=
  ∫ y in (1 / 2 - ε₀ / 2)..(1 + ε₀ / 2), rhoScaled ε₀ (u - y)

end Cl3DhN2Lattice
end
