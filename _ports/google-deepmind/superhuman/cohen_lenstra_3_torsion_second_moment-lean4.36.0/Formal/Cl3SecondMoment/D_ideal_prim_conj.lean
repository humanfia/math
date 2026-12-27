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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-- Complex conjugation `z ↦ z̄` on `K_{-D}` as a ring automorphism. -/
def ImagQuadField.conjRingEquiv (D : ℕ) : ImagQuadField D ≃+* ImagQuadField D where
  toFun := ImagQuadField.conj
  invFun := ImagQuadField.conj
  left_inv := star_star
  right_inv := star_star
  map_mul' x y := by
    change star (x * y) = star x * star y
    rw [star_mul, mul_comm]
  map_add' := star_add

private def conjIntAlgHom (D : ℕ) [Fact (IsNegFundDisc D)] :
    ImagQuadField D →ₐ[ℤ] ImagQuadField D where
  toFun := ImagQuadField.conj
  map_one' := map_one (ImagQuadField.conjRingEquiv D)
  map_mul' := map_mul (ImagQuadField.conjRingEquiv D)
  map_zero' := map_zero (ImagQuadField.conjRingEquiv D)
  map_add' := map_add (ImagQuadField.conjRingEquiv D)
  commutes' r := by
    have hr : algebraMap ℤ (ImagQuadField D) r = (r : ImagQuadField D) := by
      have h := map_intCast (algebraMap ℤ (ImagQuadField D)) r
      rwa [Int.cast_id] at h
    rw [hr]
    exact map_intCast (ImagQuadField.conjRingEquiv D) r

private lemma conj_mem_integralClosure {D : ℕ} [Fact (IsNegFundDisc D)] {z : ImagQuadField D}
    (hz : z ∈ integralClosure ℤ (ImagQuadField D)) :
    ImagQuadField.conj z ∈ integralClosure ℤ (ImagQuadField D) := by
  have hz' : IsIntegral ℤ z := hz
  exact hz'.map (conjIntAlgHom D)

/-- Conjugation ring automorphism `z ↦ z̄` on the ring of integers `𝓞_{K_{-D}}` of `K_{-D}`,
induced by complex conjugation on `K_{-D}` (which fixes `ℤ` and hence preserves integrality). -/
def conjAut (D : ℕ) [Fact (IsNegFundDisc D)] :
    NumberField.RingOfIntegers (ImagQuadField D) ≃+*
      NumberField.RingOfIntegers (ImagQuadField D) where
  toFun x := ⟨ImagQuadField.conj x.1, conj_mem_integralClosure x.2⟩
  invFun x := ⟨ImagQuadField.conj x.1, conj_mem_integralClosure x.2⟩
  left_inv x := Subtype.ext (star_star x.1)
  right_inv x := Subtype.ext (star_star x.1)
  map_mul' x y := Subtype.ext (map_mul (ImagQuadField.conjRingEquiv D) x.1 y.1)
  map_add' x y := Subtype.ext (map_add (ImagQuadField.conjRingEquiv D) x.1 y.1)

/-- For a negative fundamental discriminant `-D < 0` and an integral ideal `a ⊆ 𝓞_{K_{-D}}`,
its conjugate ideal `ā := {z̄ : z ∈ a}`, defined as the image of `a` under the conjugation ring
automorphism `conjAut D` of `𝓞_{K_{-D}}`. -/
def conjIdeal {D : ℕ} [Fact (IsNegFundDisc D)]
    (a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) :
    Ideal (NumberField.RingOfIntegers (ImagQuadField D)) :=
  Ideal.map (conjAut D).toRingHom a

/-- For a negative fundamental discriminant `-D < 0` and an integral ideal `a ⊆ 𝓞_{K_{-D}}`,
its ideal norm `N(a) := [𝓞_{K_{-D}} : a] = #(𝓞_{K_{-D}} / a)` (with `N(⊥) = 0`). -/
def idealNorm {D : ℕ} [Fact (IsNegFundDisc D)]
    (a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) : ℕ :=
  Ideal.absNorm a

/-- For a negative fundamental discriminant `-D < 0`, an integral ideal `a ⊆ 𝓞_{K_{-D}}` is
primitive if `a ≠ 0` and `a ⊈ m 𝓞_{K_{-D}}` for every integer `m > 1`. -/
def IsPrimitiveIdeal {D : ℕ} [Fact (IsNegFundDisc D)]
    (a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) : Prop :=
  a ≠ ⊥ ∧ ∀ m : ℕ, 1 < m → ¬ (a ≤ Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))})

end Cl3SecondMoment
end
