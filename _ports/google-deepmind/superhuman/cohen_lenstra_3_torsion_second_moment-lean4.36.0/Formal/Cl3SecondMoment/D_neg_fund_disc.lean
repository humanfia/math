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

/-- A natural number `D` defines a negative fundamental discriminant `-D < 0` if `D > 0` and
either (i) `D` is squarefree and `D ≡ 3 (mod 4)`, or (ii) `4 ∣ D`, `D / 4` is squarefree, and
`D / 4 ≡ 1` or `2 (mod 4)`. -/
def IsNegFundDisc (D : ℕ) : Prop :=
  0 < D ∧
    ((Squarefree D ∧ D % 4 = 3) ∨
      (4 ∣ D ∧ Squarefree (D / 4) ∧ ((D / 4) % 4 = 1 ∨ (D / 4) % 4 = 2)))

end Cl3SecondMoment
end
