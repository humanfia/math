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
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_minkowski_red_ideal

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-- `Fin 3`-indexed accessor for `(β₂, β₃, β₄)` (`0 ↦ β₂`, `1 ↦ β₃`, `2 ↦ β₄`). -/
def Rank2Datum.betaF {p : Rank2Pair} (d : Rank2Datum p) (i : Fin 3) :
    NumberField.RingOfIntegers (ImagQuadField p.D) :=
  match i.val with
  | 0 => d.beta2
  | 1 => d.beta3
  | _ => d.beta4

@[simp] theorem Rank2Datum.betaF_zero {p : Rank2Pair} (d : Rank2Datum p) :
    d.betaF 0 = d.beta2 := rfl

@[simp] theorem Rank2Datum.betaF_one {p : Rank2Pair} (d : Rank2Datum p) :
    d.betaF 1 = d.beta3 := rfl

@[simp] theorem Rank2Datum.betaF_two {p : Rank2Pair} (d : Rank2Datum p) :
    d.betaF 2 = d.beta4 := rfl

@[simp]
theorem ImagQuadField.normIm_zero {D : ℕ} :
    ImagQuadField.normIm (0 : ImagQuadField D) = 0 := by
  simp [ImagQuadField.normIm]

theorem ImagQuadField.normIm_add {D : ℕ} (z w : ImagQuadField D) :
    ImagQuadField.normIm (z + w) = ImagQuadField.normIm z + ImagQuadField.normIm w := by
  have him : (z + w).im = z.im + w.im := by simp
  rw [ImagQuadField.normIm, ImagQuadField.normIm, ImagQuadField.normIm, him]
  ring

theorem ImagQuadField.normIm_smul {D : ℕ} (q : ℚ) (z : ImagQuadField D) :
    ImagQuadField.normIm (q • z) = q * ImagQuadField.normIm z := by
  have him : (q • z).im = q * z.im := by simp
  rw [ImagQuadField.normIm, ImagQuadField.normIm, him]
  ring

/-- The `ℚ`-linear fourth-ideal map `φ : K_{-D} → ℚ³` attached to a rank-2 3-torsion datum
(Lemma 3.6), sending `ξ ↦ (im(β₂ ξ / y₁), im(β₃ ξ / y₁), im(β₄ ξ / y₁))`. -/
def fourthIdealMap {p : Rank2Pair} (d : Rank2Datum p) :
    ImagQuadField p.D →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun ξ i :=
    ImagQuadField.normIm (((d.betaF i : ImagQuadField p.D) * ξ) / (d.y1 : ImagQuadField p.D))
  map_add' ξ₁ ξ₂ := by
    ext i
    let b : ImagQuadField p.D := d.betaF i
    let y : ImagQuadField p.D := d.y1
    have h : (b * (ξ₁ + ξ₂)) / y = (b * ξ₁) / y + (b * ξ₂) / y := by
      change (b * (ξ₁ + ξ₂)) * y⁻¹ = (b * ξ₁) * y⁻¹ + (b * ξ₂) * y⁻¹
      ring
    exact (congrArg ImagQuadField.normIm h).trans (ImagQuadField.normIm_add _ _)
  map_smul' q ξ := by
    ext i
    let b : ImagQuadField p.D := d.betaF i
    let y : ImagQuadField p.D := d.y1
    have hsmul : (b * (q • ξ)) / y = q • ((b * ξ) / y) := by
      change (b * (q • ξ)) * y⁻¹ = q • ((b * ξ) * y⁻¹)
      rw [Algebra.smul_def q ξ, Algebra.smul_def q ((b * ξ) * y⁻¹)]
      ring
    exact (congrArg ImagQuadField.normIm hsmul).trans
      (ImagQuadField.normIm_smul q ((b * ξ) / y))

theorem fourthIdealMap_apply {p : Rank2Pair} (d : Rank2Datum p) (ξ : ImagQuadField p.D)
    (i : Fin 3) :
    fourthIdealMap d ξ i =
      ImagQuadField.normIm (((d.betaF i : ImagQuadField p.D) * ξ) / (d.y1 : ImagQuadField p.D)) :=
  rfl

theorem fourthIdealMap_apply_zero {p : Rank2Pair} (d : Rank2Datum p) (ξ : ImagQuadField p.D) :
    fourthIdealMap d ξ 0 =
      ImagQuadField.normIm (((d.beta2 : ImagQuadField p.D) * ξ) / (d.y1 : ImagQuadField p.D)) :=
  rfl

theorem fourthIdealMap_apply_one {p : Rank2Pair} (d : Rank2Datum p) (ξ : ImagQuadField p.D) :
    fourthIdealMap d ξ 1 =
      ImagQuadField.normIm (((d.beta3 : ImagQuadField p.D) * ξ) / (d.y1 : ImagQuadField p.D)) :=
  rfl

theorem fourthIdealMap_apply_two {p : Rank2Pair} (d : Rank2Datum p) (ξ : ImagQuadField p.D) :
    fourthIdealMap d ξ 2 =
      ImagQuadField.normIm (((d.beta4 : ImagQuadField p.D) * ξ) / (d.y1 : ImagQuadField p.D)) :=
  rfl

/-- Canonical inclusion `𝓞_{K_{-D}} →+ K_{-D}` as an additive homomorphism. -/
def ringOfIntegersCoeAddHom (D : ℕ) [Fact (IsNegFundDisc D)] :
    NumberField.RingOfIntegers (ImagQuadField D) →+ ImagQuadField D where
  toFun ξ := (ξ : ImagQuadField D)
  map_zero' := by simp
  map_add' _ _ := by simp

@[simp]
theorem ringOfIntegersCoeAddHom_apply {D : ℕ} [Fact (IsNegFundDisc D)]
    (ξ : NumberField.RingOfIntegers (ImagQuadField D)) :
    ringOfIntegersCoeAddHom D ξ = (ξ : ImagQuadField D) :=
  rfl

/-- Canonical coordinatewise inclusion `ℤ³ ↪ ℚ³` as an additive homomorphism. -/
def intCastVec3 : (Fin 3 → ℤ) →+ (Fin 3 → ℚ) where
  toFun w i := (w i : ℚ)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp]
theorem intCastVec3_apply (w : Fin 3 → ℤ) (i : Fin 3) :
    intCastVec3 w i = (w i : ℚ) :=
  rfl

theorem intCastVec3_injective : Function.Injective intCastVec3 := by
  intro w₁ w₂ h
  ext i
  have hi : (w₁ i : ℚ) = (w₂ i : ℚ) := congrFun h i
  exact Int.cast_injective hi

/-- The integer image subgroup `φ(𝔞₁) := {w ∈ ℤ³ : ∃ ξ ∈ 𝔞₁, φ(ξ) = w}` attached to a
rank-2 3-torsion datum (Lemma 3.6), defined as the pullback along `ℤ³ ↪ ℚ³` of the image of `𝔞₁`
under `fourthIdealMap d`. -/
def fourthIdealImage {p : Rank2Pair} (d : Rank2Datum p) : AddSubgroup (Fin 3 → ℤ) :=
  (d.a1.toAddSubgroup.map
    ((fourthIdealMap d).toAddMonoidHom.comp (ringOfIntegersCoeAddHom p.D))).comap intCastVec3

@[simp]
theorem mem_fourthIdealImage_iff {p : Rank2Pair} {d : Rank2Datum p} {w : Fin 3 → ℤ} :
    w ∈ fourthIdealImage d ↔
      ∃ ξ ∈ d.a1, fourthIdealMap d (ξ : ImagQuadField p.D) = fun i => (w i : ℚ) := by
  simp [fourthIdealImage, intCastVec3, ringOfIntegersCoeAddHom]

theorem mem_fourthIdealImage_iff_forall {p : Rank2Pair} {d : Rank2Datum p} {w : Fin 3 → ℤ} :
    w ∈ fourthIdealImage d ↔
      ∃ ξ ∈ d.a1, ∀ i : Fin 3, fourthIdealMap d (ξ : ImagQuadField p.D) i = (w i : ℚ) := by
  rw [mem_fourthIdealImage_iff]
  simp only [funext_iff]

/-- The orthogonal integer lattice
`n^⊥ := {w = (w₂, w₃, w₄) ∈ ℤ³ : w₂ n₂ + w₃ n₃ + w₄ n₄ = 0}` attached to a rank-2 3-torsion
datum (Lemma 3.6). -/
def nPerpLattice {p : Rank2Pair} (d : Rank2Datum p) : AddSubgroup (Fin 3 → ℤ) where
  carrier := {w | w 0 * d.n2 + w 1 * d.n3 + w 2 * d.n4 = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    change a 0 * d.n2 + a 1 * d.n3 + a 2 * d.n4 = 0 at ha
    change b 0 * d.n2 + b 1 * d.n3 + b 2 * d.n4 = 0 at hb
    show (a 0 + b 0) * d.n2 + (a 1 + b 1) * d.n3 + (a 2 + b 2) * d.n4 = 0
    linear_combination ha + hb
  neg_mem' := fun {a} ha => by
    change a 0 * d.n2 + a 1 * d.n3 + a 2 * d.n4 = 0 at ha
    show (-a 0) * d.n2 + (-a 1) * d.n3 + (-a 2) * d.n4 = 0
    linear_combination -ha

@[simp]
theorem mem_nPerpLattice_iff {p : Rank2Pair} {d : Rank2Datum p} {w : Fin 3 → ℤ} :
    w ∈ nPerpLattice d ↔ w 0 * d.n2 + w 1 * d.n3 + w 2 * d.n4 = 0 :=
  Iff.rfl

theorem mem_nPerpLattice_iff_sum {p : Rank2Pair} {d : Rank2Datum p} {w : Fin 3 → ℤ} :
    w ∈ nPerpLattice d ↔ (∑ i : Fin 3, w i * d.nF i) = 0 := by
  rw [mem_nPerpLattice_iff, Fin.sum_univ_three]
  rfl

end Cl3SecondMoment
end
