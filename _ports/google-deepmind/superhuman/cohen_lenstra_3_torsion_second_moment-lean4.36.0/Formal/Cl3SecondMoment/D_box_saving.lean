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
import Formal.Cl3SecondMoment.D_arith_funcs

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-- Archimedean box-saving parameter $\delta_j := \frac{Y_j M}{V H_j^2}$
(for positive real parameters $Y_j, V, M, H_j > 0$). -/
def boxDelta (Y V M H : ℝ) : ℝ :=
  (Y * M) / (V * H ^ 2)

/-- Archimedean rescaled box width $W_j := \frac{H_j}{\sqrt{Y_j}}$
(for positive real parameters $Y_j, H_j > 0$). -/
def boxW (Y H : ℝ) : ℝ :=
  H / Real.sqrt Y

/-- Median box-saving parameter
$\delta_{\mathrm{mid}} := \mathrm{median}(\delta_2, \delta_3, \delta_4)$
(for positive real parameters $Y_2, Y_3, Y_4, V, M, H_2, H_3, H_4 > 0$). -/
def boxDeltaMid (Y2 Y3 Y4 V M H2 H3 H4 : ℝ) : ℝ :=
  median3 (boxDelta Y2 V M H2) (boxDelta Y3 V M H3) (boxDelta Y4 V M H4)

/-- Median rescaled box width
$W_{\mathrm{mid}} := \mathrm{median}(W_2, W_3, W_4)$
(for positive real parameters $Y_2, Y_3, Y_4, H_2, H_3, H_4 > 0$). -/
def boxWMid (Y2 Y3 Y4 H2 H3 H4 : ℝ) : ℝ :=
  median3 (boxW Y2 H2) (boxW Y3 H3) (boxW Y4 H4)

/-- Archimedean box-saving factor $D_{\mathrm{mid}}$, equal to $1$ if
$\delta_{\mathrm{mid}} \ge 1/1000$ and $\delta_{\mathrm{mid}}^{-1}$ if
$\delta_{\mathrm{mid}} < 1/1000$
(for positive real parameters $Y_2, Y_3, Y_4, V, M, H_2, H_3, H_4 > 0$). -/
def boxDmid (Y2 Y3 Y4 V M H2 H3 H4 : ℝ) : ℝ :=
  if (1 : ℝ) / 1000 ≤ boxDeltaMid Y2 Y3 Y4 V M H2 H3 H4 then 1
  else (boxDeltaMid Y2 Y3 Y4 V M H2 H3 H4)⁻¹

end Cl3SecondMoment
end
