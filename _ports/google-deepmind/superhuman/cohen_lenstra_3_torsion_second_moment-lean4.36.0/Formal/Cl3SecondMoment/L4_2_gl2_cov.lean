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
import Formal.Cl3SecondMoment.D_quartic_inv
import Formal.Cl3SecondMoment.L2_5_int

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private structure Coeff5 (R : Type*) where
  c₀ : R
  c₁ : R
  c₂ : R
  c₃ : R
  c₄ : R

private lemma Coeff5.ext {R : Type*} {v w : Coeff5 R}
    (h0 : v.c₀ = w.c₀) (h1 : v.c₁ = w.c₁) (h2 : v.c₂ = w.c₂)
    (h3 : v.c₃ = w.c₃) (h4 : v.c₄ = w.c₄) : v = w := by
  cases v; cases w; simp_all

private def Coeff5.map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v : Coeff5 R) : Coeff5 S where
  c₀ := f v.c₀
  c₁ := f v.c₁
  c₂ := f v.c₂
  c₃ := f v.c₃
  c₄ := f v.c₄

private def Coeff5.act {R : Type*} [CommRing R] (α β γ δ : R) (v : Coeff5 R) : Coeff5 R where
  c₀ := v.c₀ * δ ^ 4 + v.c₁ * β * δ ^ 3 + v.c₂ * β ^ 2 * δ ^ 2 + v.c₃ * β ^ 3 * δ + v.c₄ * β ^ 4
  c₁ := 4 * v.c₀ * γ * δ ^ 3 + v.c₁ * (α * δ ^ 3 + 3 * β * γ * δ ^ 2) +
    v.c₂ * (2 * α * β * δ ^ 2 + 2 * β ^ 2 * γ * δ) +
    v.c₃ * (3 * α * β ^ 2 * δ + β ^ 3 * γ) + 4 * v.c₄ * α * β ^ 3
  c₂ := 6 * v.c₀ * γ ^ 2 * δ ^ 2 + v.c₁ * (3 * α * γ * δ ^ 2 + 3 * β * γ ^ 2 * δ) +
    v.c₂ * (α ^ 2 * δ ^ 2 + 4 * α * β * γ * δ + β ^ 2 * γ ^ 2) +
    v.c₃ * (3 * α ^ 2 * β * δ + 3 * α * β ^ 2 * γ) + 6 * v.c₄ * α ^ 2 * β ^ 2
  c₃ := 4 * v.c₀ * γ ^ 3 * δ + v.c₁ * (3 * α * γ ^ 2 * δ + β * γ ^ 3) +
    v.c₂ * (2 * α ^ 2 * γ * δ + 2 * α * β * γ ^ 2) +
    v.c₃ * (α ^ 3 * δ + 3 * α ^ 2 * β * γ) + 4 * v.c₄ * α ^ 3 * β
  c₄ := v.c₀ * γ ^ 4 + v.c₁ * α * γ ^ 3 + v.c₂ * α ^ 2 * γ ^ 2 + v.c₃ * α ^ 3 * γ + v.c₄ * α ^ 4

private lemma Coeff5.map_act {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (α β γ δ : R) (v : Coeff5 R) :
    (v.act α β γ δ).map f = (v.map f).act (f α) (f β) (f γ) (f δ) := by
  apply Coeff5.ext
  · simp only [Coeff5.map, Coeff5.act, map_add, map_mul, map_pow]
  · simp only [Coeff5.map, Coeff5.act, map_add, map_mul, map_pow, map_ofNat]
  · simp only [Coeff5.map, Coeff5.act, map_add, map_mul, map_pow, map_ofNat]
  · simp only [Coeff5.map, Coeff5.act, map_add, map_mul, map_pow, map_ofNat]
  · simp only [Coeff5.map, Coeff5.act, map_add, map_mul, map_pow]

private def Coeff5.evalHomog {R : Type*} [CommRing R] (v : Coeff5 R) (u w : R) : R :=
  v.c₀ * w ^ 4 + v.c₁ * u * w ^ 3 + v.c₂ * u ^ 2 * w ^ 2 + v.c₃ * u ^ 3 * w + v.c₄ * u ^ 4

private lemma Coeff5.evalHomog_act {R : Type*} [CommRing R] (α β γ δ u w : R) (v : Coeff5 R) :
    (v.act α β γ δ).evalHomog u w = v.evalHomog (α * u + β * w) (γ * u + δ * w) := by
  unfold Coeff5.evalHomog Coeff5.act
  ring

private def Coeff5.toPoly {R : Type*} [CommRing R] (v : Coeff5 R) : Polynomial R :=
  Polynomial.C v.c₀ + Polynomial.C v.c₁ * Polynomial.X + Polynomial.C v.c₂ * Polynomial.X ^ 2 +
    Polynomial.C v.c₃ * Polynomial.X ^ 3 + Polynomial.C v.c₄ * Polynomial.X ^ 4

private lemma Coeff5.coeff_toPoly {R : Type*} [CommRing R] (v : Coeff5 R) :
    v.toPoly.coeff 0 = v.c₀ ∧ v.toPoly.coeff 1 = v.c₁ ∧ v.toPoly.coeff 2 = v.c₂ ∧
      v.toPoly.coeff 3 = v.c₃ ∧ v.toPoly.coeff 4 = v.c₄ := by
  simp [Coeff5.toPoly, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow,
    Polynomial.coeff_C]

private lemma Coeff5.toPoly_injective {R : Type*} [CommRing R] {v w : Coeff5 R}
    (h : v.toPoly = w.toPoly) : v = w := by
  have hv := v.coeff_toPoly
  have hw := w.coeff_toPoly
  rw [h] at hv
  exact Coeff5.ext (hv.1.symm.trans hw.1) (hv.2.1.symm.trans hw.2.1)
    (hv.2.2.1.symm.trans hw.2.2.1) (hv.2.2.2.1.symm.trans hw.2.2.2.1)
    (hv.2.2.2.2.symm.trans hw.2.2.2.2)

private lemma Coeff5.toPoly_eq_evalHomog {R : Type*} [CommRing R] (v : Coeff5 R) :
    v.toPoly = (v.map Polynomial.C).evalHomog Polynomial.X 1 := by
  unfold Coeff5.toPoly Coeff5.evalHomog Coeff5.map
  ring

private lemma Coeff5.toPoly_act {R : Type*} [CommRing R] (α β γ δ : R) (v : Coeff5 R) :
    (v.act α β γ δ).toPoly =
      (v.map Polynomial.C).evalHomog
        (Polynomial.C α * Polynomial.X + Polynomial.C β)
        (Polynomial.C γ * Polynomial.X + Polynomial.C δ) := by
  rw [Coeff5.toPoly_eq_evalHomog, Coeff5.map_act, Coeff5.evalHomog_act]
  simp only [mul_one]

private lemma Coeff5.act_mul {R : Type*} [CommRing R]
    (α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : R) (v : Coeff5 R) :
    (v.act α₁ β₁ γ₁ δ₁).act α₂ β₂ γ₂ δ₂ =
      v.act (α₁ * α₂ + β₁ * γ₂) (α₁ * β₂ + β₁ * δ₂)
        (γ₁ * α₂ + δ₁ * γ₂) (γ₁ * β₂ + δ₁ * δ₂) := by
  apply Coeff5.toPoly_injective
  rw [Coeff5.toPoly_act, Coeff5.toPoly_act, Coeff5.map_act, Coeff5.evalHomog_act]
  have h1 : Polynomial.C α₁ * (Polynomial.C α₂ * Polynomial.X + Polynomial.C β₂) +
      Polynomial.C β₁ * (Polynomial.C γ₂ * Polynomial.X + Polynomial.C δ₂) =
      Polynomial.C (α₁ * α₂ + β₁ * γ₂) * Polynomial.X + Polynomial.C (α₁ * β₂ + β₁ * δ₂) := by
    simp only [map_add, map_mul]; ring
  have h2 : Polynomial.C γ₁ * (Polynomial.C α₂ * Polynomial.X + Polynomial.C β₂) +
      Polynomial.C δ₁ * (Polynomial.C γ₂ * Polynomial.X + Polynomial.C δ₂) =
      Polynomial.C (γ₁ * α₂ + δ₁ * γ₂) * Polynomial.X + Polynomial.C (γ₁ * β₂ + δ₁ * δ₂) := by
    simp only [map_add, map_mul]; ring
  rw [h1, h2]

private lemma quarticI_c_act_swap {R : Type*} [CommRing R] (v : Coeff5 R) :
    let w := v.act 0 1 1 0
    quarticI_c w.c₀ w.c₁ w.c₂ w.c₃ w.c₄ = quarticI_c v.c₀ v.c₁ v.c₂ v.c₃ v.c₄ := by
  dsimp only [Coeff5.act, quarticI_c]
  ring

private lemma quarticJ_c_act_swap {R : Type*} [CommRing R] (v : Coeff5 R) :
    let w := v.act 0 1 1 0
    quarticJ_c w.c₀ w.c₁ w.c₂ w.c₃ w.c₄ = quarticJ_c v.c₀ v.c₁ v.c₂ v.c₃ v.c₄ := by
  dsimp only [Coeff5.act, quarticJ_c]
  ring

private lemma quarticI_c_act_upper {R : Type*} [CommRing R] (a b d : R) (v : Coeff5 R) :
    let w := v.act a b 0 d
    quarticI_c w.c₀ w.c₁ w.c₂ w.c₃ w.c₄ = (a * d) ^ 4 * quarticI_c v.c₀ v.c₁ v.c₂ v.c₃ v.c₄ := by
  dsimp only [Coeff5.act, quarticI_c]
  ring

private lemma quarticJ_c_act_upper {R : Type*} [CommRing R] (a b d : R) (v : Coeff5 R) :
    let w := v.act a b 0 d
    quarticJ_c w.c₀ w.c₁ w.c₂ w.c₃ w.c₄ = (a * d) ^ 6 * quarticJ_c v.c₀ v.c₁ v.c₂ v.c₃ v.c₄ := by
  dsimp only [Coeff5.act, quarticJ_c]
  ring

private lemma Coeff5.act_bruhat {R : Type*} [CommRing R] (α β γ δ : R) (v : Coeff5 R) :
    (v.act α β γ δ).act γ 0 0 γ =
      ((v.act 1 α 0 γ).act 0 1 1 0).act γ δ 0 (-(α * δ - β * γ)) := by
  rw [Coeff5.act_mul, Coeff5.act_mul, Coeff5.act_mul]
  congr 1 <;> ring

private lemma quarticI_c_act_scaled {R : Type*} [CommRing R] (α β γ δ : R) (v : Coeff5 R) :
    let w := v.act α β γ δ
    γ ^ 8 * quarticI_c w.c₀ w.c₁ w.c₂ w.c₃ w.c₄ =
      γ ^ 8 * ((α * δ - β * γ) ^ 4 * quarticI_c v.c₀ v.c₁ v.c₂ v.c₃ v.c₄) := by
  dsimp only
  have hL := quarticI_c_act_upper γ 0 γ (v.act α β γ δ)
  have hR1 := quarticI_c_act_upper γ δ (-(α * δ - β * γ)) ((v.act 1 α 0 γ).act 0 1 1 0)
  have hR2 := quarticI_c_act_swap (v.act 1 α 0 γ)
  have hR3 := quarticI_c_act_upper 1 α γ v
  dsimp only at hL hR1 hR2 hR3
  rw [Coeff5.act_bruhat α β γ δ v] at hL
  rw [hR1, hR2, hR3] at hL
  calc
    γ ^ 8 * quarticI_c (v.act α β γ δ).c₀ (v.act α β γ δ).c₁ (v.act α β γ δ).c₂
        (v.act α β γ δ).c₃ (v.act α β γ δ).c₄
      = (γ * γ) ^ 4 * quarticI_c (v.act α β γ δ).c₀ (v.act α β γ δ).c₁ (v.act α β γ δ).c₂
          (v.act α β γ δ).c₃ (v.act α β γ δ).c₄ := by ring
    _ = (γ * -(α * δ - β * γ)) ^ 4 * ((1 * γ) ^ 4 * quarticI_c v.c₀ v.c₁ v.c₂ v.c₃ v.c₄) := hL.symm
    _ = γ ^ 8 * ((α * δ - β * γ) ^ 4 * quarticI_c v.c₀ v.c₁ v.c₂ v.c₃ v.c₄) := by ring

private lemma quarticJ_c_act_scaled {R : Type*} [CommRing R] (α β γ δ : R) (v : Coeff5 R) :
    let w := v.act α β γ δ
    γ ^ 12 * quarticJ_c w.c₀ w.c₁ w.c₂ w.c₃ w.c₄ =
      γ ^ 12 * ((α * δ - β * γ) ^ 6 * quarticJ_c v.c₀ v.c₁ v.c₂ v.c₃ v.c₄) := by
  dsimp only
  have hL := quarticJ_c_act_upper γ 0 γ (v.act α β γ δ)
  have hR1 := quarticJ_c_act_upper γ δ (-(α * δ - β * γ)) ((v.act 1 α 0 γ).act 0 1 1 0)
  have hR2 := quarticJ_c_act_swap (v.act 1 α 0 γ)
  have hR3 := quarticJ_c_act_upper 1 α γ v
  dsimp only at hL hR1 hR2 hR3
  rw [Coeff5.act_bruhat α β γ δ v] at hL
  rw [hR1, hR2, hR3] at hL
  calc
    γ ^ 12 * quarticJ_c (v.act α β γ δ).c₀ (v.act α β γ δ).c₁ (v.act α β γ δ).c₂
        (v.act α β γ δ).c₃ (v.act α β γ δ).c₄
      = (γ * γ) ^ 6 * quarticJ_c (v.act α β γ δ).c₀ (v.act α β γ δ).c₁ (v.act α β γ δ).c₂
          (v.act α β γ δ).c₃ (v.act α β γ δ).c₄ := by ring
    _ = (γ * -(α * δ - β * γ)) ^ 6 * ((1 * γ) ^ 6 * quarticJ_c v.c₀ v.c₁ v.c₂ v.c₃ v.c₄) := hL.symm
    _ = γ ^ 12 * ((α * δ - β * γ) ^ 6 * quarticJ_c v.c₀ v.c₁ v.c₂ v.c₃ v.c₄) := by ring

private lemma quarticDisc_c_mul_27 {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ c₄ : R) :
    27 * quarticDisc_c c₀ c₁ c₂ c₃ c₄ =
      4 * quarticI_c c₀ c₁ c₂ c₃ c₄ ^ 3 - quarticJ_c c₀ c₁ c₂ c₃ c₄ ^ 2 := by
  unfold quarticDisc_c quarticI_c quarticJ_c
  ring

private lemma map_quarticI_c {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c₀ c₁ c₂ c₃ c₄ : R) :
    f (quarticI_c c₀ c₁ c₂ c₃ c₄) = quarticI_c (f c₀) (f c₁) (f c₂) (f c₃) (f c₄) := by
  simp only [quarticI_c, map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma map_quarticJ_c {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c₀ c₁ c₂ c₃ c₄ : R) :
    f (quarticJ_c c₀ c₁ c₂ c₃ c₄) = quarticJ_c (f c₀) (f c₁) (f c₂) (f c₃) (f c₄) := by
  simp only [quarticJ_c, map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma map_quarticDisc_c {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c₀ c₁ c₂ c₃ c₄ : R) :
    f (quarticDisc_c c₀ c₁ c₂ c₃ c₄) = quarticDisc_c (f c₀) (f c₁) (f c₂) (f c₃) (f c₄) := by
  simp only [quarticDisc_c, map_add, map_sub, map_mul, map_pow, map_ofNat]

private def univV : Coeff5 (MvPolynomial (Fin 9) ℤ) :=
  ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4⟩

private def univW : Coeff5 (MvPolynomial (Fin 9) ℤ) :=
  univV.act (MvPolynomial.X 5) (MvPolynomial.X 6) (MvPolynomial.X 7) (MvPolynomial.X 8)

private lemma quartic_act_univ :
    quarticI_c univW.c₀ univW.c₁ univW.c₂ univW.c₃ univW.c₄ =
        (MvPolynomial.X 5 * MvPolynomial.X 8 - MvPolynomial.X 6 * MvPolynomial.X 7) ^ 4 *
          quarticI_c univV.c₀ univV.c₁ univV.c₂ univV.c₃ univV.c₄ ∧
      quarticJ_c univW.c₀ univW.c₁ univW.c₂ univW.c₃ univW.c₄ =
        (MvPolynomial.X 5 * MvPolynomial.X 8 - MvPolynomial.X 6 * MvPolynomial.X 7) ^ 6 *
          quarticJ_c univV.c₀ univV.c₁ univV.c₂ univV.c₃ univV.c₄ ∧
      quarticDisc_c univW.c₀ univW.c₁ univW.c₂ univW.c₃ univW.c₄ =
        (MvPolynomial.X 5 * MvPolynomial.X 8 - MvPolynomial.X 6 * MvPolynomial.X 7) ^ 12 *
          quarticDisc_c univV.c₀ univV.c₁ univV.c₂ univV.c₃ univV.c₄ := by
  have hγ : (MvPolynomial.X 7 : MvPolynomial (Fin 9) ℤ) ≠ 0 := by
    intro h
    have := congr_arg (MvPolynomial.eval (fun _ : Fin 9 => (1 : ℤ))) h
    simp at this
  have hγ8 : (MvPolynomial.X 7 : MvPolynomial (Fin 9) ℤ) ^ 8 ≠ 0 := pow_ne_zero 8 hγ
  have hγ12 : (MvPolynomial.X 7 : MvPolynomial (Fin 9) ℤ) ^ 12 ≠ 0 := pow_ne_zero 12 hγ
  have h27 : (27 : MvPolynomial (Fin 9) ℤ) ≠ 0 := by
    intro h
    have := congr_arg (MvPolynomial.eval (fun _ : Fin 9 => (1 : ℤ))) h
    rw [map_ofNat, map_zero] at this
    omega
  have hI : quarticI_c univW.c₀ univW.c₁ univW.c₂ univW.c₃ univW.c₄ =
      (MvPolynomial.X 5 * MvPolynomial.X 8 - MvPolynomial.X 6 * MvPolynomial.X 7) ^ 4 *
        quarticI_c univV.c₀ univV.c₁ univV.c₂ univV.c₃ univV.c₄ :=
    mul_left_cancel₀ hγ8
      (quarticI_c_act_scaled (MvPolynomial.X 5) (MvPolynomial.X 6) (MvPolynomial.X 7)
        (MvPolynomial.X 8) univV)
  have hJ : quarticJ_c univW.c₀ univW.c₁ univW.c₂ univW.c₃ univW.c₄ =
      (MvPolynomial.X 5 * MvPolynomial.X 8 - MvPolynomial.X 6 * MvPolynomial.X 7) ^ 6 *
        quarticJ_c univV.c₀ univV.c₁ univV.c₂ univV.c₃ univV.c₄ :=
    mul_left_cancel₀ hγ12
      (quarticJ_c_act_scaled (MvPolynomial.X 5) (MvPolynomial.X 6) (MvPolynomial.X 7)
        (MvPolynomial.X 8) univV)
  have hDisc27 : 27 * quarticDisc_c univW.c₀ univW.c₁ univW.c₂ univW.c₃ univW.c₄ =
      27 * ((MvPolynomial.X 5 * MvPolynomial.X 8 - MvPolynomial.X 6 * MvPolynomial.X 7) ^ 12 *
        quarticDisc_c univV.c₀ univV.c₁ univV.c₂ univV.c₃ univV.c₄) := by
    rw [quarticDisc_c_mul_27, hI, hJ]
    have hv := quarticDisc_c_mul_27 univV.c₀ univV.c₁ univV.c₂ univV.c₃ univV.c₄
    calc
      4 * ((MvPolynomial.X 5 * MvPolynomial.X 8 - MvPolynomial.X 6 * MvPolynomial.X 7) ^ 4 *
            quarticI_c univV.c₀ univV.c₁ univV.c₂ univV.c₃ univV.c₄) ^ 3 -
          ((MvPolynomial.X 5 * MvPolynomial.X 8 - MvPolynomial.X 6 * MvPolynomial.X 7) ^ 6 *
            quarticJ_c univV.c₀ univV.c₁ univV.c₂ univV.c₃ univV.c₄) ^ 2
        = (MvPolynomial.X 5 * MvPolynomial.X 8 - MvPolynomial.X 6 * MvPolynomial.X 7) ^ 12 *
            (4 * quarticI_c univV.c₀ univV.c₁ univV.c₂ univV.c₃ univV.c₄ ^ 3 -
              quarticJ_c univV.c₀ univV.c₁ univV.c₂ univV.c₃ univV.c₄ ^ 2) := by ring
      _ = (MvPolynomial.X 5 * MvPolynomial.X 8 - MvPolynomial.X 6 * MvPolynomial.X 7) ^ 12 *
            (27 * quarticDisc_c univV.c₀ univV.c₁ univV.c₂ univV.c₃ univV.c₄) := by rw [← hv]
      _ = 27 * ((MvPolynomial.X 5 * MvPolynomial.X 8 - MvPolynomial.X 6 * MvPolynomial.X 7) ^ 12 *
            quarticDisc_c univV.c₀ univV.c₁ univV.c₂ univV.c₃ univV.c₄) := by ring
  exact ⟨hI, hJ, mul_left_cancel₀ h27 hDisc27⟩

theorem quarticDisc_gl2_covariant {R : Type*} [CommRing R]
    (C₀ C₁ C₂ C₃ C₄ α β γ₀ δ : R)
    (G : Polynomial R)
    (hG : G =
      Polynomial.C C₀ * (Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ) ^ 4 +
        Polynomial.C C₁ * (Polynomial.C α * Polynomial.X + Polynomial.C β) *
          (Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ) ^ 3 +
        Polynomial.C C₂ * (Polynomial.C α * Polynomial.X + Polynomial.C β) ^ 2 *
          (Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ) ^ 2 +
        Polynomial.C C₃ * (Polynomial.C α * Polynomial.X + Polynomial.C β) ^ 3 *
          (Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ) +
        Polynomial.C C₄ * (Polynomial.C α * Polynomial.X + Polynomial.C β) ^ 4) :
    quarticI G = (α * δ - β * γ₀) ^ 4 * quarticI_c C₀ C₁ C₂ C₃ C₄ ∧
      quarticJ G = (α * δ - β * γ₀) ^ 6 * quarticJ_c C₀ C₁ C₂ C₃ C₄ ∧
      quarticDisc G = (α * δ - β * γ₀) ^ 12 * quarticDisc_c C₀ C₁ C₂ C₃ C₄ ∧
      (∀ c : R, quarticDisc (Polynomial.C c * G) = c ^ 6 * quarticDisc G) := by
  let v : Coeff5 R := ⟨C₀, C₁, C₂, C₃, C₄⟩
  let w : Coeff5 R := v.act α β γ₀ δ
  have hGw : G = w.toPoly := by
    rw [hG, Coeff5.toPoly_act]
    rfl
  have hcoeff := w.coeff_toPoly
  rw [← hGw] at hcoeff
  have hGI : quarticI G = quarticI_c w.c₀ w.c₁ w.c₂ w.c₃ w.c₄ := by
    unfold quarticI
    rw [hcoeff.1, hcoeff.2.1, hcoeff.2.2.1, hcoeff.2.2.2.1, hcoeff.2.2.2.2]
  have hGJ : quarticJ G = quarticJ_c w.c₀ w.c₁ w.c₂ w.c₃ w.c₄ := by
    unfold quarticJ
    rw [hcoeff.1, hcoeff.2.1, hcoeff.2.2.1, hcoeff.2.2.2.1, hcoeff.2.2.2.2]
  have hGDisc : quarticDisc G = quarticDisc_c w.c₀ w.c₁ w.c₂ w.c₃ w.c₄ := by
    unfold quarticDisc
    rw [hcoeff.1, hcoeff.2.1, hcoeff.2.2.1, hcoeff.2.2.2.1, hcoeff.2.2.2.2]
  let vals : Fin 9 → R := ![C₀, C₁, C₂, C₃, C₄, α, β, γ₀, δ]
  let φ : MvPolynomial (Fin 9) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) vals
  have hφ0 : φ (MvPolynomial.X 0) = C₀ := by simp [φ, vals]
  have hφ1 : φ (MvPolynomial.X 1) = C₁ := by simp [φ, vals]
  have hφ2 : φ (MvPolynomial.X 2) = C₂ := by simp [φ, vals]
  have hφ3 : φ (MvPolynomial.X 3) = C₃ := by simp [φ, vals]
  have hφ4 : φ (MvPolynomial.X 4) = C₄ := by simp [φ, vals]
  have hφ5 : φ (MvPolynomial.X 5) = α := by simp [φ, vals]
  have hφ6 : φ (MvPolynomial.X 6) = β := by simp [φ, vals]
  have hφ7 : φ (MvPolynomial.X 7) = γ₀ := by simp [φ, vals]
  have hφ8 : φ (MvPolynomial.X 8) = δ := by simp [φ, vals]
  have hvU : univV.map φ = v := Coeff5.ext hφ0 hφ1 hφ2 hφ3 hφ4
  have hwU : univW.map φ = w := by
    rw [univW, Coeff5.map_act, hvU, hφ5, hφ6, hφ7, hφ8]
  have hv0 : φ univV.c₀ = C₀ := hφ0
  have hv1 : φ univV.c₁ = C₁ := hφ1
  have hv2 : φ univV.c₂ = C₂ := hφ2
  have hv3 : φ univV.c₃ = C₃ := hφ3
  have hv4 : φ univV.c₄ = C₄ := hφ4
  have hw0 : φ univW.c₀ = w.c₀ := congr_arg Coeff5.c₀ hwU
  have hw1 : φ univW.c₁ = w.c₁ := congr_arg Coeff5.c₁ hwU
  have hw2 : φ univW.c₂ = w.c₂ := congr_arg Coeff5.c₂ hwU
  have hw3 : φ univW.c₃ = w.c₃ := congr_arg Coeff5.c₃ hwU
  have hw4 : φ univW.c₄ = w.c₄ := congr_arg Coeff5.c₄ hwU
  obtain ⟨hIu, hJu, hDiscu⟩ := quartic_act_univ
  have hI_res : quarticI G = (α * δ - β * γ₀) ^ 4 * quarticI_c C₀ C₁ C₂ C₃ C₄ := by
    rw [hGI]
    have h := congr_arg φ hIu
    rw [map_quarticI_c, map_mul, map_pow, map_sub, map_mul, map_mul, map_quarticI_c] at h
    rw [hw0, hw1, hw2, hw3, hw4, hv0, hv1, hv2, hv3, hv4, hφ5, hφ6, hφ7, hφ8] at h
    exact h
  have hJ_res : quarticJ G = (α * δ - β * γ₀) ^ 6 * quarticJ_c C₀ C₁ C₂ C₃ C₄ := by
    rw [hGJ]
    have h := congr_arg φ hJu
    rw [map_quarticJ_c, map_mul, map_pow, map_sub, map_mul, map_mul, map_quarticJ_c] at h
    rw [hw0, hw1, hw2, hw3, hw4, hv0, hv1, hv2, hv3, hv4, hφ5, hφ6, hφ7, hφ8] at h
    exact h
  have hDisc_res : quarticDisc G = (α * δ - β * γ₀) ^ 12 * quarticDisc_c C₀ C₁ C₂ C₃ C₄ := by
    rw [hGDisc]
    have h := congr_arg φ hDiscu
    rw [map_quarticDisc_c, map_mul, map_pow, map_sub, map_mul, map_mul, map_quarticDisc_c] at h
    rw [hw0, hw1, hw2, hw3, hw4, hv0, hv1, hv2, hv3, hv4, hφ5, hφ6, hφ7, hφ8] at h
    exact h
  refine ⟨hI_res, hJ_res, hDisc_res, ?_⟩
  intro c
  unfold quarticDisc
  simp only [Polynomial.coeff_C_mul]
  unfold quarticDisc_c
  ring

end Cl3SecondMoment
end
