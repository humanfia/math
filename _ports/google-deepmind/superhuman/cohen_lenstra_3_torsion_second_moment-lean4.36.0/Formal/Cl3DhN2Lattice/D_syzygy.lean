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

/-- The elimination rational function `y = (v₁² + v₂ t₁) / s²` on `F⁵`,
with `x = ![v₁, v₂, t₁, t₂]`. -/
def syzygyY {F : Type*} [Field F] (x : Fin 4 → F) (s : F) : F :=
  (x 0 ^ 2 + x 1 * x 2) / s ^ 2

/-- The elimination rational function `z = (v₂² + v₁ t₂) / s²` on `F⁵`. -/
def syzygyZ {F : Type*} [Field F] (x : Fin 4 → F) (s : F) : F :=
  (x 1 ^ 2 + x 0 * x 3) / s ^ 2

/-- The elimination rational function `r = (t₁ t₂ - v₁ v₂) / s²` on `F⁵`. -/
def syzygyR {F : Type*} [Field F] (x : Fin 4 → F) (s : F) : F :=
  (x 2 * x 3 - x 0 * x 1) / s ^ 2

/-- The elimination rational function `D = (4 y z - r²) / s²` on `F⁵`. -/
def syzygyD {F : Type*} [Field F] (x : Fin 4 → F) (s : F) : F :=
  (4 * syzygyY x s * syzygyZ x s - syzygyR x s ^ 2) / s ^ 2

/-- The elimination rational function `u₁ = (z t₁ + y v₂) / s` on `F⁵`. -/
def syzygyU1 {F : Type*} [Field F] (x : Fin 4 → F) (s : F) : F :=
  (syzygyZ x s * x 2 + syzygyY x s * x 1) / s

/-- The elimination rational function `u₂ = (y t₂ + z v₁) / s` on `F⁵`. -/
def syzygyU2 {F : Type*} [Field F] (x : Fin 4 → F) (s : F) : F :=
  (syzygyY x s * x 3 + syzygyZ x s * x 0) / s

/-- The elimination rational function `w₁ = (t₁² t₂ - 3 t₁ v₁ v₂ - 2 v₁³) / s³` on `F⁵`. -/
def syzygyW1 {F : Type*} [Field F] (x : Fin 4 → F) (s : F) : F :=
  (x 2 ^ 2 * x 3 - 3 * x 2 * x 0 * x 1 - 2 * x 0 ^ 3) / s ^ 3

/-- The elimination rational function `w₂ = (t₁ t₂² - 3 t₂ v₁ v₂ - 2 v₂³) / s³` on `F⁵`. -/
def syzygyW2 {F : Type*} [Field F] (x : Fin 4 → F) (s : F) : F :=
  (x 2 * x 3 ^ 2 - 3 * x 3 * x 0 * x 1 - 2 * x 1 ^ 3) / s ^ 3

/-- The rational syzygy map `Φ_s : F⁴ → F⁴`, `Φ_s(v₁, v₂, t₁, t₂) = (D, r, y, v₁)`. -/
def syzygyPhi {F : Type*} [Field F] (s : F) (x : Fin 4 → F) : Fin 4 → F :=
  ![syzygyD x s, syzygyR x s, syzygyY x s, x 0]

/-- The homogeneous quartic polynomial
`D_num(v₁, v₂, t₁, t₂) = -t₁² t₂² + 6 t₁ t₂ v₁ v₂ + 4 t₁ v₂³ + 4 t₂ v₁³ + 3 v₁² v₂²`
evaluated on `x = ![v₁, v₂, t₁, t₂] ∈ R⁴` over any commutative ring `R`. -/
def Dnum {R : Type*} [CommRing R] (x : Fin 4 → R) : R :=
  -(x 2 ^ 2 * x 3 ^ 2) + 6 * x 2 * x 3 * x 0 * x 1 + 4 * x 2 * x 1 ^ 3 +
    4 * x 3 * x 0 ^ 3 + 3 * x 0 ^ 2 * x 1 ^ 2

/-- The integral polynomial map `Φ̃ : R⁴ → R⁴`,
`Φ̃(v₁, v₂, t₁, t₂) = (D_num(v₁, v₂, t₁, t₂), t₁ t₂ - v₁ v₂, v₁² + v₂ t₁, v₁)`. -/
def syzygyPhiTilde {R : Type*} [CommRing R] (x : Fin 4 → R) : Fin 4 → R :=
  ![Dnum x, x 2 * x 3 - x 0 * x 1, x 0 ^ 2 + x 1 * x 2, x 0]

/-- `D_num` as a multivariate polynomial in `MvPolynomial (Fin 4) R`. -/
def DnumPoly (R : Type*) [CommRing R] : MvPolynomial (Fin 4) R :=
  Dnum (MvPolynomial.X : Fin 4 → MvPolynomial (Fin 4) R)

/-- The integral polynomial map `Φ̃` as a 4-tuple of multivariate polynomials in
`MvPolynomial (Fin 4) R`. -/
def syzygyPhiTildePoly (R : Type*) [CommRing R] : Fin 4 → MvPolynomial (Fin 4) R :=
  syzygyPhiTilde (MvPolynomial.X : Fin 4 → MvPolynomial (Fin 4) R)

/-- The quadratic `F`-algebra `A = F[X] / (X² + D)`, modeled as `QuadraticAlgebra F (-D) 0`
(with generator `X = QuadraticAlgebra.omega = ⟨0, 1⟩` satisfying `X² + D = 0`). -/
abbrev SyzygyAlgebra {F : Type*} [Field F] (D : F) : Type _ :=
  QuadraticAlgebra F (-D) 0

/-- The involution `a + bX ↦ a - bX` on `QuadraticAlgebra F a 0` (in particular on
`SyzygyAlgebra D = QuadraticAlgebra F (-D) 0`). -/
def syzygyConj {F : Type*} [Field F] {a : F}
    (ξ : QuadraticAlgebra F a 0) : QuadraticAlgebra F a 0 :=
  ⟨ξ.re, -ξ.im⟩

/-- The norm `N(ξ) = ξ * conj(ξ)` (valued in `F`, since `(ξ * syzygyConj ξ).im = 0`)
on `QuadraticAlgebra F a 0`. -/
def syzygyNorm {F : Type*} [Field F] {a : F}
    (ξ : QuadraticAlgebra F a 0) : F :=
  (ξ * syzygyConj ξ).re

/-- The element `α₁ = (u₁ + v₁ X) / 2` in `F[X] / (X² + D)`. -/
def syzygyAlpha1 {F : Type*} [Field F] (x : Fin 4 → F) (s : F) :
    SyzygyAlgebra (syzygyD x s) :=
  ⟨syzygyU1 x s / 2, x 0 / 2⟩

/-- The element `α₂ = (u₂ + v₂ X) / 2` in `F[X] / (X² + D)`. -/
def syzygyAlpha2 {F : Type*} [Field F] (x : Fin 4 → F) (s : F) :
    SyzygyAlgebra (syzygyD x s) :=
  ⟨syzygyU2 x s / 2, x 1 / 2⟩

/-- The element `γ = (r + s X) / 2` in `F[X] / (X² + D)`. -/
def syzygyGamma {F : Type*} [Field F] (x : Fin 4 → F) (s : F) :
    SyzygyAlgebra (syzygyD x s) :=
  ⟨syzygyR x s / 2, s / 2⟩

/-- The element `β₁ = (w₁ + t₁ X) / 2` in `F[X] / (X² + D)`. -/
def syzygyBeta1 {F : Type*} [Field F] (x : Fin 4 → F) (s : F) :
    SyzygyAlgebra (syzygyD x s) :=
  ⟨syzygyW1 x s / 2, x 2 / 2⟩

/-- The element `β₂ = (w₂ + t₂ X) / 2` in `F[X] / (X² + D)`. -/
def syzygyBeta2 {F : Type*} [Field F] (x : Fin 4 → F) (s : F) :
    SyzygyAlgebra (syzygyD x s) :=
  ⟨syzygyW2 x s / 2, x 3 / 2⟩

end Cl3DhN2Lattice
end
