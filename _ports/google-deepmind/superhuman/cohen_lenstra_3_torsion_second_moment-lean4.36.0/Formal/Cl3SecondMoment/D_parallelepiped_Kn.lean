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
import Formal.Cl3SecondMoment.D_box_saving
import Formal.Cl3SecondMoment.D_arith_funcs

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-- The unique real cube root $\mathrm{cbrt}(x)$ of a real number $x$, equal to
$x^{1/3}$ if $x \ge 0$ and $-(-x)^{1/3}$ if $x < 0$. -/
def realCbrt (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ))

set_option linter.unusedVariables false in
/-- Concrete shrunk parallelepiped $K_n \subseteq \mathbb{R}^3$ (for the sorted ordering
$\delta_2 \le \delta_3 \le \delta_4$), given real box parameters
$Y_2, Y_3, Y_4, V, M, H_2, H_3, H_4$ and integers $v_1, q_2, q_3, q_4 \in \mathbb{Z}$.
Coordinates `0, 1, 2 : Fin 3` correspond to $(x_2, x_3, x_4)$. -/
def shrunkParallelepipedKn (Y2 Y3 Y4 V M H2 H3 H4 : ℝ) (v1 q2 q3 q4 : ℤ) :
    Set (Fin 3 → ℝ) :=
  let δ3 : ℝ := boxDelta Y3 V M H3
  let ρ3 : ℝ := realCbrt ((q3 : ℝ) / (q2 : ℝ))
  let ρ4 : ℝ := (v1 : ℝ) / ((q2 : ℝ) * ρ3)
  let ρTilde : ℝ × ℝ :=
    if |ρ3| ≤ 3 * H3 / H2 ∧ |ρ4| ≤ 3 * H4 / H2 then (ρ3, ρ4) else (0, 0)
  if (1 : ℝ) / 1000 ≤ δ3 then
    {x : Fin 3 → ℝ |
      x 0 ∈ Set.Icc (-(2 * H2)) (2 * H2) ∧
      x 1 ∈ Set.Icc (-(2 * H3)) (2 * H3) ∧
      x 2 ∈ Set.Icc (-(2 * H4)) (2 * H4)}
  else
    {x : Fin 3 → ℝ |
      |x 0| ≤ 2 * H2 ∧
      |x 1 - ρTilde.1 * x 0| ≤ 60 * δ3 * H3 ∧
      |x 2 - ρTilde.2 * x 0| ≤ 120 * δ3 * H4}

/-- The Regime $1$ box
$K_n^{(1)} := [-2 H_2, 2 H_2] \times [-2 H_3, 2 H_3] \times [-2 H_4^{\mathrm{eff}}, 2 H_4^{\mathrm{eff}}] \subseteq \mathbb{R}^3$.
Coordinates `0, 1, 2 : Fin 3` correspond to $(x_2, x_3, x_4)$. -/
def regime1BoxKn (H2 H3 H4eff : ℝ) : Set (Fin 3 → ℝ) :=
  {x : Fin 3 → ℝ |
    x 0 ∈ Set.Icc (-(2 * H2)) (2 * H2) ∧
    x 1 ∈ Set.Icc (-(2 * H3)) (2 * H3) ∧
    x 2 ∈ Set.Icc (-(2 * H4eff)) (2 * H4eff)}

/-- The rescaled body
$K_u(F_2, F_3, F_4; K) := \{(x_2, x_3, x_4) \in \mathbb{R}^3 : (F_2 x_2, F_3 x_3, F_4 x_4) \in K\}$
(for positive scaling factors $F_2, F_3, F_4 > 0$ and $K \subseteq \mathbb{R}^3$).
Coordinates `0, 1, 2 : Fin 3` correspond to $(x_2, x_3, x_4)$. -/
def rescaledBodyKu (F2 F3 F4 : ℝ) (K : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) :=
  {x : Fin 3 → ℝ | ![F2 * x 0, F3 * x 1, F4 * x 2] ∈ K}

end Cl3SecondMoment
end
