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
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_psi

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

/-- A triple `(a, b, c) ∈ ℤ³` is a reduced primitive positive definite binary quadratic form of
discriminant `-D` if `a > 0`, `b² - 4 a c = -D`, `gcd(a, b, c) = 1`, `|b| ≤ a ≤ c`, and `b ≥ 0`
whenever `|b| = a` or `a = c`. (This automatically implies `D ≥ 3` and `IsNegDisc D`.) -/
def IsReducedForm (D : ℕ) (a b c : ℤ) : Prop :=
  0 < a ∧
  b ^ 2 - 4 * a * c = -(D : ℤ) ∧
  Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1 ∧
  |b| ≤ a ∧
  a ≤ c ∧
  ((|b| = a ∨ a = c) → 0 ≤ b)

/-- The strict fundamental domain
`ℱ' := {z = x + i y₀ ∈ ℱ : (|x| = 1 / 2 ∨ x² + y₀² = 1) → x ≤ 0}`
for `PSL₂(ℤ)` in the upper half-plane `ℍ`. -/
def strictFundDom : Set UpperHalfPlane :=
  {z | z ∈ fundDom ∧ ((|z.re| = 1 / 2 ∨ z.re ^ 2 + z.im ^ 2 = 1) → z.re ≤ 0)}

open Classical in
/-- The ideal `𝔞₀(a, b, c) := ℤ a + ℤ ((-b + i√D) / 2) ⊂ 𝒪_{-D}` associated to a binary quadratic
form `(a, b, c)` of discriminant `-D` (modeled as a total function in `D, a, b`, defaulting to `⊥`
if `(-b + i√D) / 2 ∉ 𝒪_{-D}`). Whenever `b² - 4 a c = -D`, the element `(-b + i√D) / 2` lies in
`𝒪_{-D}` and this ideal coincides with the `ℤ`-span `ℤ a + ℤ ((-b + i√D) / 2)`. -/
def formIdeal (D : ℕ) (a b : ℤ) : Ideal (quadOrder D) :=
  if h : (-(b : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2 ∈ quadOrder D then
    Ideal.span
      {(a : quadOrder D), (⟨(-(b : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2, h⟩ : quadOrder D)}
  else
    ⊥

open Classical in
/-- The ideal `ℤ a + ℤ ((-b + i√D) / 2) ⊂ 𝒪_{K_{-D}}` in the maximal order corresponding to
`formIdeal D a b` via the shared embedding into `ℂ` (defaulting to `⊥` if `(-b + i√D) / 2` does not
lie in the image of `𝒪_{K_{-D}}` in `ℂ`). When `-D` is a negative fundamental discriminant, this is
the image of `formIdeal D a b` under the canonical isomorphism `𝒪_{-D} ≃+* 𝒪_{K_{-D}}`. -/
def formMaxIdeal (D : ℕ) (a b : ℤ) : Ideal (quadInt D) :=
  if h : ∃ β : quadInt D,
      ((algebraMap (quadInt D) (quadField D) β : quadField D) : ℂ) =
        (-(b : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2 then
    Ideal.span {(a : quadInt D), h.choose}
  else
    ⊥

/-- The root `τ(a, b) := (-b + i√D) / (2 a) ∈ ℍ` of a positive definite binary quadratic form
`(a, b, c)` of discriminant `-D` (defaulting to `i` if `D = 0` or `a ≤ 0`). -/
def formRoot (D : ℕ) (a b : ℤ) : UpperHalfPlane :=
  if h : 0 < D ∧ 0 < a then
    ⟨(-(b : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / (2 * (a : ℂ)), by
      have h2a : (2 * (a : ℂ)) = ((2 * (a : ℝ) : ℝ) : ℂ) := by simp
      have hnum : (-(b : ℂ) + Complex.I * (Real.sqrt D : ℂ)).im = Real.sqrt D := by simp
      rw [h2a, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im,
        Complex.ofReal_im, Complex.ofReal_re, hnum, mul_zero, zero_add]
      exact mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h.1))
        (inv_pos.mpr (mul_pos zero_lt_two (Int.cast_pos.mpr h.2)))⟩
  else
    ⟨Complex.I, by simp⟩

open Classical in
/-- For a negative discriminant `-D` and a class `c ∈ Pic(𝒪_{-D})`, the CM point `τ_c ∈ ℍ` is
`τ(a₀, b₀)` for the (unique) reduced primitive positive definite binary quadratic form
`(a₀, b₀, c₀)` of discriminant `-D` whose associated ideal `𝔞₀(a₀, b₀, c₀)` represents `c⁻¹` in
`Pic(𝒪_{-D})` (defaulting to `i` if no such form exists). -/
def cmPoint (D : ℕ) (c : picOrder D) : UpperHalfPlane :=
  if h : ∃ f : ℤ × ℤ × ℤ,
      IsReducedForm D f.1 f.2.1 f.2.2 ∧
      RepresentsPicClass D (formIdeal D f.1 f.2.1) c⁻¹ then
    formRoot D h.choose.1 h.choose.2.1
  else
    ⟨Complex.I, by simp⟩

open Classical in
/-- For a negative fundamental discriminant `-D` and a class `c ∈ Cl(K_{-D})`, the CM point
`τ_c ∈ ℍ` is `τ(a₀, b₀)` for the (unique) reduced primitive positive definite binary quadratic form
`(a₀, b₀, c₀)` of discriminant `-D` whose corresponding ideal in `𝒪_{K_{-D}}` (via the canonical
isomorphism `𝒪_{-D} ≃+* 𝒪_{K_{-D}}`) represents `c⁻¹` in `Cl(K_{-D})` (defaulting to `i` if `-D` is
not fundamental or no such form exists). -/
def cmPointMax (D : ℕ) (c : ClassGroup (quadInt D)) : UpperHalfPlane :=
  if h : IsNegFundDisc D ∧
      (∃ f : ℤ × ℤ × ℤ,
        IsReducedForm D f.1 f.2.1 f.2.2 ∧
        RepresentsMaxClass D (formMaxIdeal D f.1 f.2.1) c⁻¹) then
    formRoot D h.2.choose.1 h.2.choose.2.1
  else
    ⟨Complex.I, by simp⟩

end Cl3DhN2Lattice
end
