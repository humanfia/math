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

/-- For a natural number `D` with `-D` a negative fundamental discriminant and a natural number `ℓ`,
the `ℓ`-torsion subgroup `Cl(K_{-D})[ℓ] := {c ∈ Cl(K_{-D}) : c ^ ℓ = 1}` of the ideal class group
of `𝒪_{K_{-D}}`. -/
def clTorsion (D : ℕ) [Fact (IsNegFundDisc D)] (ℓ : ℕ) :
    Subgroup (ClassGroup (NumberField.RingOfIntegers (ImagQuadField D))) where
  carrier := {c | c ^ ℓ = 1}
  mul_mem' := fun {a b} ha hb => by
    show (a * b) ^ ℓ = 1
    rw [_root_.mul_pow, show a ^ ℓ = 1 from ha, show b ^ ℓ = 1 from hb, _root_.one_mul]
  one_mem' := by
    show (1 : ClassGroup (NumberField.RingOfIntegers (ImagQuadField D))) ^ ℓ = 1
    exact _root_.one_pow ℓ
  inv_mem' := fun {a} ha => by
    show a⁻¹ ^ ℓ = 1
    rw [_root_.inv_pow, show a ^ ℓ = 1 from ha, _root_.inv_one]

/-- An ideal class in `Cl(K_{-D})` lies in `clTorsion D ℓ` if and only if `c ^ ℓ = 1`. -/
@[simp]
theorem mem_clTorsion_iff {D : ℕ} [Fact (IsNegFundDisc D)] {ℓ : ℕ}
    {c : ClassGroup (NumberField.RingOfIntegers (ImagQuadField D))} :
    c ∈ clTorsion D ℓ ↔ c ^ ℓ = 1 :=
  Iff.rfl

/-- The `ℓ`-torsion subgroup `clTorsion D ℓ` is finite, as a subgroup of the finite ideal class
group of `K_{-D}`. -/
instance instFiniteClTorsion (D : ℕ) [Fact (IsNegFundDisc D)] (ℓ : ℕ) :
    _root_.Finite (clTorsion D ℓ) :=
  inferInstanceAs
    (_root_.Finite
      {c : ClassGroup (NumberField.RingOfIntegers (ImagQuadField D)) // c ∈ clTorsion D ℓ})

/-- The cardinality `#Cl(K_{-D})[ℓ]` of the `ℓ`-torsion subgroup of the ideal class group of
`K_{-D}` when `-D` is a negative fundamental discriminant, and `0` otherwise. -/
def clTorsionCard (D ℓ : ℕ) : ℕ :=
  open scoped Classical in
  if h : IsNegFundDisc D then
    Nat.card (@clTorsion D ⟨h⟩ ℓ)
  else
    0

/-- When `-D` is a negative fundamental discriminant, `clTorsionCard D ℓ` equals `Nat.card` of
`clTorsion D ℓ`. -/
theorem clTorsionCard_eq_natCard (D : ℕ) [hD : Fact (IsNegFundDisc D)] (ℓ : ℕ) :
    clTorsionCard D ℓ = Nat.card (clTorsion D ℓ) := by
  unfold clTorsionCard
  rw [_root_.dif_pos hD.out]

/-- When `-D` is not a negative fundamental discriminant, `clTorsionCard D ℓ = 0`. -/
theorem clTorsionCard_of_not_isNegFundDisc {D : ℕ} (hD : ¬ IsNegFundDisc D) (ℓ : ℕ) :
    clTorsionCard D ℓ = 0 := by
  unfold clTorsionCard
  rw [_root_.dif_neg hD]

end Cl3SecondMoment
end
