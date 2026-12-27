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
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_ideal_prim_conj

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-- For a negative fundamental discriminant `-D < 0`, a nonzero integral ideal `a ⊆ 𝓞_{K_{-D}}`
is Minkowski-reduced if there exist integers `y, b, c' ∈ ℤ` with `y = N(a) ≥ 1`,
`b² - 4 y c' = -D`, `-y < b ≤ y ≤ c'` (with `b ≥ 0` if `y = c'`), and
`a = ℤ y + ℤ ((b + √(-D)) / 2)`. -/
def IsMinkowskiReducedIdeal {D : ℕ} [Fact (IsNegFundDisc D)]
    (a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) : Prop :=
  a ≠ ⊥ ∧
    ∃ (y b c' : ℤ) (ω : NumberField.RingOfIntegers (ImagQuadField D)),
      y = (idealNorm a : ℤ) ∧
      1 ≤ y ∧
      b ^ 2 - 4 * y * c' = -(D : ℤ) ∧
      -y < b ∧
      b ≤ y ∧
      y ≤ c' ∧
      (y = c' → 0 ≤ b) ∧
      (ω : ImagQuadField D) = ImagQuadField.mkHalf D (b : ℚ) 1 ∧
      (a : Set (NumberField.RingOfIntegers (ImagQuadField D))) =
        {x | ∃ p q : ℤ,
          x = (p : NumberField.RingOfIntegers (ImagQuadField D)) *
                (y : NumberField.RingOfIntegers (ImagQuadField D)) +
              (q : NumberField.RingOfIntegers (ImagQuadField D)) * ω}

end Cl3SecondMoment
end
