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

/-- Formal quartic invariant `I` on coefficients `c₀, c₁, c₂, c₃, c₄` in a commutative ring. -/
def quarticI_c {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ c₄ : R) : R :=
  12 * c₄ * c₀ - 3 * c₃ * c₁ + c₂ ^ 2

/-- Formal quartic invariant `J` on coefficients `c₀, c₁, c₂, c₃, c₄` in a commutative ring. -/
def quarticJ_c {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ c₄ : R) : R :=
  72 * c₄ * c₂ * c₀ + 9 * c₃ * c₂ * c₁ - 27 * c₄ * c₁ ^ 2 - 27 * c₀ * c₃ ^ 2 - 2 * c₂ ^ 3

/-- Universal integral quartic discriminant polynomial evaluated on coefficients
`c₀, c₁, c₂, c₃, c₄` in any commutative ring, satisfying `27 * disc₄ = 4 * I ^ 3 - J ^ 2`. -/
def quarticDisc_c {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ c₄ : R) : R :=
  256 * c₄ ^ 3 * c₀ ^ 3 - 192 * c₄ ^ 2 * c₃ * c₁ * c₀ ^ 2 -
    128 * c₄ ^ 2 * c₂ ^ 2 * c₀ ^ 2 + 144 * c₄ ^ 2 * c₂ * c₁ ^ 2 * c₀ -
    27 * c₄ ^ 2 * c₁ ^ 4 + 144 * c₄ * c₃ ^ 2 * c₂ * c₀ ^ 2 -
    6 * c₄ * c₃ ^ 2 * c₁ ^ 2 * c₀ - 80 * c₄ * c₃ * c₂ ^ 2 * c₁ * c₀ +
    18 * c₄ * c₃ * c₂ * c₁ ^ 3 + 16 * c₄ * c₂ ^ 4 * c₀ -
    4 * c₄ * c₂ ^ 3 * c₁ ^ 2 - 27 * c₃ ^ 4 * c₀ ^ 2 +
    18 * c₃ ^ 3 * c₂ * c₁ * c₀ - 4 * c₃ ^ 3 * c₁ ^ 3 -
    4 * c₃ ^ 2 * c₂ ^ 3 * c₀ + c₃ ^ 2 * c₂ ^ 2 * c₁ ^ 2

/-- Formal quartic invariant `I(f)` of a polynomial `f` via its degree `≤ 4` coefficients. -/
def quarticI {R : Type*} [CommRing R] (f : Polynomial R) : R :=
  quarticI_c (f.coeff 0) (f.coeff 1) (f.coeff 2) (f.coeff 3) (f.coeff 4)

/-- Formal quartic invariant `J(f)` of a polynomial `f` via its degree `≤ 4` coefficients. -/
def quarticJ {R : Type*} [CommRing R] (f : Polynomial R) : R :=
  quarticJ_c (f.coeff 0) (f.coeff 1) (f.coeff 2) (f.coeff 3) (f.coeff 4)

/-- Formal quartic discriminant `disc₄(f)` of a polynomial `f` via its degree `≤ 4` coefficients;
for `f : Polynomial ℤ`, this equals the exact integer quotient
`(4 * (quarticI f) ^ 3 - (quarticJ f) ^ 2) / 27`. -/
def quarticDisc {R : Type*} [CommRing R] (f : Polynomial R) : R :=
  quarticDisc_c (f.coeff 0) (f.coeff 1) (f.coeff 2) (f.coeff 3) (f.coeff 4)

/-- Universal integral polynomial `I(c₀, c₁, c₂, c₃, c₄) ∈ ℤ[c₀, ..., c₄]`. -/
def quarticIPoly : MvPolynomial (Fin 5) ℤ :=
  quarticI_c (MvPolynomial.X (0 : Fin 5)) (MvPolynomial.X (1 : Fin 5))
    (MvPolynomial.X (2 : Fin 5)) (MvPolynomial.X (3 : Fin 5)) (MvPolynomial.X (4 : Fin 5))

/-- Universal integral polynomial `J(c₀, c₁, c₂, c₃, c₄) ∈ ℤ[c₀, ..., c₄]`. -/
def quarticJPoly : MvPolynomial (Fin 5) ℤ :=
  quarticJ_c (MvPolynomial.X (0 : Fin 5)) (MvPolynomial.X (1 : Fin 5))
    (MvPolynomial.X (2 : Fin 5)) (MvPolynomial.X (3 : Fin 5)) (MvPolynomial.X (4 : Fin 5))

/-- Universal integral polynomial `disc₄^poly(c₀, c₁, c₂, c₃, c₄) ∈ ℤ[c₀, ..., c₄]`
satisfying `27 * quarticDiscPoly = 4 * quarticIPoly ^ 3 - quarticJPoly ^ 2`. -/
def quarticDiscPoly : MvPolynomial (Fin 5) ℤ :=
  quarticDisc_c (MvPolynomial.X (0 : Fin 5)) (MvPolynomial.X (1 : Fin 5))
    (MvPolynomial.X (2 : Fin 5)) (MvPolynomial.X (3 : Fin 5)) (MvPolynomial.X (4 : Fin 5))

end Cl3SecondMoment
end
