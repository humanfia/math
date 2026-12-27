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
namespace Cl3SecondMoment

/-- Universal polynomial `P_{12}(V_1, Q_2, Q_3, Q_4, X_2, X_3, X_4)` over any commutative ring,
homogeneous of degree `4` in `(V_1, Q_2, Q_3, Q_4)` and degree `6` in `(X_2, X_3, X_4)`. -/
def polyP12 {R : Type*} [CommRing R] (V1 Q2 Q3 Q4 X2 X3 X4 : R) : R :=
  X2 ^ 6 * Q3 ^ 2 * Q4 ^ 2 + X3 ^ 6 * Q2 ^ 2 * Q4 ^ 2 + X4 ^ 6 * Q2 ^ 2 * Q3 ^ 2 -
    6 * X2 * X3 * X4 * V1 ^ 2 * (X2 ^ 3 * Q3 * Q4 + X3 ^ 3 * Q2 * Q4 + X4 ^ 3 * Q2 * Q3) +
    (-2 * Q2 * Q3 * Q4 + 4 * V1 ^ 3) *
      (X2 ^ 3 * X3 ^ 3 * Q4 + X2 ^ 3 * X4 ^ 3 * Q3 + X3 ^ 3 * X4 ^ 3 * Q2) +
    3 * X2 ^ 2 * X3 ^ 2 * X4 ^ 2 * V1 * (4 * Q2 * Q3 * Q4 - V1 ^ 3)

end Cl3SecondMoment
end
