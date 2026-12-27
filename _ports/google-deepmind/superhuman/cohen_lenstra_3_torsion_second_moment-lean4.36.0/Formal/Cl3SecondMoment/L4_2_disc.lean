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
import Formal.Cl3SecondMoment.D_m1_zero_quartic
import Formal.Cl3SecondMoment.L2_5_int
import Formal.Cl3SecondMoment.L4_2_mink_Fk
import Formal.Cl3SecondMoment.L4_2_gl2_cov
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_rank2_pair

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma quarticDisc_C_mul {R : Type*} [CommRing R] (c : R) (f : Polynomial R) :
    quarticDisc (Polynomial.C c * f) = c ^ 6 * quarticDisc f := by
  simp only [quarticDisc, quarticDisc_c, Polynomial.coeff_C_mul]
  ring

private lemma quarticDisc_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : Polynomial R) :
    quarticDisc (f.map φ) = φ (quarticDisc f) := by
  simp only [quarticDisc, quarticDisc_c, Polynomial.coeff_map,
    map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma phi_hom_eq {R : Type*} [CommRing R] (u2 u3 u4 X Y Z : R)
    (hY : u3 * Y = -u2 * X - u4 * Z) :
    let s1 := u2 + u3 + u4
    u3 ^ 2 * (4 * X * Y * Z * (X + Y + Z) - (X * Y + X * Z + Y * Z) ^ 2) =
      (-u4 ^ 2) * Z ^ 4 +
        (2 * u4 * (2 * u4 - s1)) * X * Z ^ 3 +
        (6 * u2 * u4 - s1 ^ 2) * X ^ 2 * Z ^ 2 +
        (2 * u2 * (2 * u2 - s1)) * X ^ 3 * Z +
        (-u2 ^ 2) * X ^ 4 := by
  dsimp only
  have h1 : u3 ^ 2 * (4 * X * Y * Z * (X + Y + Z) - (X * Y + X * Z + Y * Z) ^ 2) =
      4 * X * (u3 * Y) * Z * (u3 * X + u3 * Y + u3 * Z) -
        (X * (u3 * Y) + u3 * X * Z + (u3 * Y) * Z) ^ 2 := by
    ring
  rw [h1, hY]
  ring

private lemma quarticDisc_c_mul_27 {R : Type*} [CommRing R] (c0 c1 c2 c3 c4 : R) :
    27 * quarticDisc_c c0 c1 c2 c3 c4 =
      4 * quarticI_c c0 c1 c2 c3 c4 ^ 3 - quarticJ_c c0 c1 c2 c3 c4 ^ 2 := by
  dsimp only [quarticDisc_c, quarticI_c, quarticJ_c]
  ring

private lemma quarticI_H_hom {R : Type*} [CommRing R] (u2 u3 u4 : R) :
    let s1 := u2 + u3 + u4
    let s3 := u2 * u3 * u4
    quarticI_c (-u4 ^ 2) (2 * u4 * (2 * u4 - s1)) (6 * u2 * u4 - s1 ^ 2)
      (2 * u2 * (2 * u2 - s1)) (-u2 ^ 2) = s1 * (s1 ^ 3 - 24 * s3) := by
  dsimp only [quarticI_c]
  ring

private lemma quarticJ_H_hom {R : Type*} [CommRing R] (u2 u3 u4 : R) :
    let s1 := u2 + u3 + u4
    let s3 := u2 * u3 * u4
    quarticJ_c (-u4 ^ 2) (2 * u4 * (2 * u4 - s1)) (6 * u2 * u4 - s1 ^ 2)
      (2 * u2 * (2 * u2 - s1)) (-u2 ^ 2) =
      2 * (s1 ^ 6 - 36 * s1 ^ 3 * s3 + 216 * s3 ^ 2) := by
  dsimp only [quarticJ_c]
  ring

private lemma quarticDisc_H_hom {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (u2 u3 u4 : R) :
    let s1 := u2 + u3 + u4
    let s3 := u2 * u3 * u4
    quarticDisc_c (-u4 ^ 2) (2 * u4 * (2 * u4 - s1)) (6 * u2 * u4 - s1 ^ 2)
      (2 * u2 * (2 * u2 - s1)) (-u2 ^ 2) =
      256 * s3 ^ 3 * (s1 ^ 3 - 27 * s3) := by
  dsimp only
  have h27ne : (27 : R) ≠ 0 := by
    exact_mod_cast (show (27 : ℕ) ≠ 0 by decide)
  apply mul_left_cancel₀ h27ne
  rw [quarticDisc_c_mul_27, quarticI_H_hom, quarticJ_H_hom]
  ring

private lemma quarticDisc_P_int (a1 b1 a2 b2 H0 k : ℤ) :
    let Δ := a1 * b2 - a2 * b1
    let x : Polynomial ℤ := Polynomial.C a1 * Polynomial.X + Polynomial.C (a2 * k)
    let y : Polynomial ℤ := Polynomial.C b1 * Polynomial.X + Polynomial.C (b2 * k)
    let z : Polynomial ℤ := Polynomial.C H0 - x - y
    let P : Polynomial ℤ :=
      Polynomial.C (4 * H0) * x * y * z - (x * y + x * z + y * z) ^ 2
    quarticDisc P =
      256 * H0 ^ 2 * (Δ * k) ^ 3 * (H0 * a1 - Δ * k) ^ 3 * (H0 * b1 + Δ * k) ^ 3 *
        (H0 * (a1 - b1) ^ 3 - 9 * Δ * k * quadFormQ a1 b1) := by
  let R := MvPolynomial (Fin 6) ℤ
  let X0 : R := MvPolynomial.X 0
  let X1 : R := MvPolynomial.X 1
  let X2 : R := MvPolynomial.X 2
  let X3 : R := MvPolynomial.X 3
  let X4 : R := MvPolynomial.X 4
  let X5 : R := MvPolynomial.X 5
  let Δu : R := X0 * X3 - X2 * X1
  let u2 : R := X4 * X1 + Δu * X5
  let u3 : R := -X4 * X0 + Δu * X5
  let u4 : R := Δu * X5
  let s1 : R := u2 + u3 + u4
  let C0 : R := -u4 ^ 2
  let C1 : R := 2 * u4 * (2 * u4 - s1)
  let C2 : R := 6 * u2 * u4 - s1 ^ 2
  let C3 : R := 2 * u2 * (2 * u2 - s1)
  let C4 : R := -u2 ^ 2
  let α : R := X0
  let β : R := X2 * X5
  let γ0 : R := -(X0 + X1)
  let δ : R := X4 - (X2 + X3) * X5
  let xu : Polynomial R := Polynomial.C α * Polynomial.X + Polynomial.C β
  let yu : Polynomial R := Polynomial.C X1 * Polynomial.X + Polynomial.C (X3 * X5)
  let zu : Polynomial R := Polynomial.C γ0 * Polynomial.X + Polynomial.C δ
  let Pu : Polynomial R :=
    Polynomial.C (4 * X4) * xu * yu * zu - (xu * yu + xu * zu + yu * zu) ^ 2
  let Gu : Polynomial R :=
    Polynomial.C C0 * (Polynomial.C γ0 * Polynomial.X + Polynomial.C δ) ^ 4 +
      Polynomial.C C1 * (Polynomial.C α * Polynomial.X + Polynomial.C β) *
        (Polynomial.C γ0 * Polynomial.X + Polynomial.C δ) ^ 3 +
      Polynomial.C C2 * (Polynomial.C α * Polynomial.X + Polynomial.C β) ^ 2 *
        (Polynomial.C γ0 * Polynomial.X + Polynomial.C δ) ^ 2 +
      Polynomial.C C3 * (Polynomial.C α * Polynomial.X + Polynomial.C β) ^ 3 *
        (Polynomial.C γ0 * Polynomial.X + Polynomial.C δ) +
      Polynomial.C C4 * (Polynomial.C α * Polynomial.X + Polynomial.C β) ^ 4
  have hzu : zu = Polynomial.C X4 - xu - yu := by
    dsimp only [xu, yu, zu, α, β, γ0, δ]
    simp only [map_add, map_sub, map_neg, map_mul]
    ring
  have hY : Polynomial.C u3 * yu = -Polynomial.C u2 * xu - Polynomial.C u4 * zu := by
    dsimp only [xu, yu, zu, α, β, γ0, δ, u2, u3, u4, Δu]
    simp only [map_add, map_sub, map_neg, map_mul]
    ring
  have hsum : xu + yu + zu = Polynomial.C X4 := by
    rw [hzu]
    ring
  have hGu : Polynomial.C (u3 ^ 2) * Pu = Gu := by
    have hphi := phi_hom_eq (Polynomial.C u2) (Polynomial.C u3) (Polynomial.C u4) xu yu zu hY
    have hlhs : Polynomial.C (u3 ^ 2) * Pu =
        Polynomial.C u3 ^ 2 *
          (4 * xu * yu * zu * (xu + yu + zu) - (xu * yu + xu * zu + yu * zu) ^ 2) := by
      rw [hsum]
      dsimp only [Pu]
      rw [map_pow, map_mul, map_ofNat]
      ring
    rw [hlhs, hphi]
    dsimp only [Gu, xu, yu, zu, C0, C1, C2, C3, C4, s1]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
  have hcov := (quarticDisc_gl2_covariant C0 C1 C2 C3 C4 α β γ0 δ Gu rfl).2.2.1
  have hdet : α * δ - β * γ0 = -u3 := by
    dsimp only [α, β, γ0, δ, u3, Δu]
    ring
  have hdisc_mul : u3 ^ 12 * quarticDisc Pu = u3 ^ 12 * quarticDisc_c C0 C1 C2 C3 C4 := by
    have h1 : quarticDisc Gu = u3 ^ 12 * quarticDisc Pu := by
      rw [← hGu, quarticDisc_C_mul]
      ring
    rw [← h1, hcov, hdet]
    ring
  have hu3 : u3 ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (![1, 0, 0, 0, 1, 0] : Fin 6 → ℤ)) h0
    simp [u3, Δu, X0, X1, X2, X3, X4, X5] at hev
  have hdisc_Pu : quarticDisc Pu =
      256 * X4 ^ 2 * (Δu * X5) ^ 3 * (X4 * X0 - Δu * X5) ^ 3 * (X4 * X1 + Δu * X5) ^ 3 *
        (X4 * (X0 - X1) ^ 3 - 9 * Δu * X5 * (X0 ^ 2 + X0 * X1 + X1 ^ 2)) := by
    rw [mul_left_cancel₀ (pow_ne_zero 12 hu3) hdisc_mul]
    dsimp only [C0, C1, C2, C3, C4, s1]
    rw [quarticDisc_H_hom u2 u3 u4]
    dsimp only [u2, u3, u4]
    ring
  let v : Fin 6 → ℤ := fun i =>
    if i.val = 0 then a1
    else if i.val = 1 then b1
    else if i.val = 2 then a2
    else if i.val = 3 then b2
    else if i.val = 4 then H0
    else k
  let φ : R →+* ℤ := MvPolynomial.eval v
  have hX0 : φ X0 = a1 := by dsimp only [φ, X0]; rw [MvPolynomial.eval_X]; simp [v]
  have hX1 : φ X1 = b1 := by dsimp only [φ, X1]; rw [MvPolynomial.eval_X]; simp [v]
  have hX2 : φ X2 = a2 := by dsimp only [φ, X2]; rw [MvPolynomial.eval_X]; simp [v]
  have hX3 : φ X3 = b2 := by dsimp only [φ, X3]; rw [MvPolynomial.eval_X]; simp [v]
  have hX4 : φ X4 = H0 := by dsimp only [φ, X4]; rw [MvPolynomial.eval_X]; simp [v]
  have hX5 : φ X5 = k := by dsimp only [φ, X5]; rw [MvPolynomial.eval_X]; simp [v]
  have hΔ : φ Δu = a1 * b2 - a2 * b1 := by
    dsimp only [Δu]
    rw [map_sub, map_mul, map_mul, hX0, hX1, hX2, hX3]
  have h4X4 : φ (4 * X4) = 4 * H0 := by rw [map_mul, map_ofNat, hX4]
  have hX25 : φ (X2 * X5) = a2 * k := by rw [map_mul, hX2, hX5]
  have hX35 : φ (X3 * X5) = b2 * k := by rw [map_mul, hX3, hX5]
  have hmap : Pu.map φ =
      let x : Polynomial ℤ := Polynomial.C a1 * Polynomial.X + Polynomial.C (a2 * k)
      let y : Polynomial ℤ := Polynomial.C b1 * Polynomial.X + Polynomial.C (b2 * k)
      let z : Polynomial ℤ := Polynomial.C H0 - x - y
      Polynomial.C (4 * H0) * x * y * z - (x * y + x * z + y * z) ^ 2 := by
    dsimp only [Pu]
    rw [hzu]
    dsimp only [xu, yu, α, β]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
    rw [h4X4, hX0, hX25, hX1, hX35, hX4]
  dsimp only
  rw [← hmap, quarticDisc_map, hdisc_Pu]
  simp only [map_mul, map_sub, map_add, map_pow, map_ofNat]
  rw [hΔ, hX0, hX1, hX4, hX5]
  dsimp only [quadFormQ]

private lemma m1ZeroQuartic_exact_disc
    (d2 h gh : ℕ) (a1 b1 a2 b2 k : ℤ)
    (hd2 : 1 ≤ d2) (hgh : 1 ≤ gh) (hgh_dvd : gh ∣ h)
    (hdet : a1 * b2 - a2 * b1 = (d2 : ℤ))
    (hdvd1 : (d2 : ℤ) ∣ quadFormQ a1 b1)
    (hdvd12 : (d2 : ℤ) ∣ quadBilinQ a1 b1 a2 b2)
    (hdvd2 : (d2 : ℤ) ∣ quadFormQ a2 b2) :
    quarticDisc (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k) =
      256 * (d2 : ℤ) ^ 2 * (h : ℤ) ^ 6 * ((h / gh : ℕ) : ℤ) ^ 8 * k ^ 3 *
        (a1 * (d2 : ℤ) * (gh : ℤ) ^ 2 * (h : ℤ) - k) ^ 3 *
        (b1 * (d2 : ℤ) * (gh : ℤ) ^ 2 * (h : ℤ) + k) ^ 3 *
        ((a1 - b1) ^ 3 * (d2 : ℤ) * (gh : ℤ) ^ 2 * (h : ℤ) -
          9 * quadFormQ a1 b1 * k) := by
  let h1 : ℤ := ((h / gh : ℕ) : ℤ)
  let d' : ℤ := (h : ℤ) * (gh : ℤ) * (d2 : ℤ)
  let H0 : ℤ := (h : ℤ) * (gh : ℤ) ^ 2 * (d2 : ℤ) ^ 2
  let q11 : ℤ := quadFormQ a1 b1 / (d2 : ℤ)
  let q12 : ℤ := quadBilinQ a1 b1 a2 b2 / (d2 : ℤ)
  let q22 : ℤ := quadFormQ a2 b2 / (d2 : ℤ)
  let x : Polynomial ℤ := Polynomial.C a1 * Polynomial.X + Polynomial.C (a2 * k)
  let y : Polynomial ℤ := Polynomial.C b1 * Polynomial.X + Polynomial.C (b2 * k)
  let z : Polynomial ℤ := Polynomial.C H0 - x - y
  let U : Polynomial ℤ :=
    Polynomial.C (d' * (h : ℤ)) * (x + y) -
      Polynomial.C h1 *
        (Polynomial.C q11 * Polynomial.X ^ 2 +
          Polynomial.C (q12 * k) * Polynomial.X +
          Polynomial.C (q22 * k ^ 2))
  let P : Polynomial ℤ :=
    Polynomial.C (4 * H0) * x * y * z - (x * y + x * z + y * z) ^ 2
  have hh_eq : (gh : ℤ) * h1 = (h : ℤ) := by
    dsimp only [h1]
    exact_mod_cast Nat.mul_div_cancel' hgh_dvd
  have hq11 : (d2 : ℤ) * q11 = quadFormQ a1 b1 := Int.mul_ediv_cancel' hdvd1
  have hq12 : (d2 : ℤ) * q12 = quadBilinQ a1 b1 a2 b2 := Int.mul_ediv_cancel' hdvd12
  have hq22 : (d2 : ℤ) * q22 = quadFormQ a2 b2 := Int.mul_ediv_cancel' hdvd2
  have hQ_poly :
      Polynomial.C (quadFormQ a1 b1) * Polynomial.X ^ 2 +
        Polynomial.C (quadBilinQ a1 b1 a2 b2 * k) * Polynomial.X +
        Polynomial.C (quadFormQ a2 b2 * k ^ 2) =
        x ^ 2 + x * y + y ^ 2 := by
    dsimp only [x, y, quadFormQ, quadBilinQ]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hU : Polynomial.C ((gh : ℤ) * (d2 : ℤ)) * U =
      Polynomial.C (h : ℤ) * (x * y + x * z + y * z) := by
    have hcoeff1 : (gh : ℤ) * (d2 : ℤ) * (d' * (h : ℤ)) = (h : ℤ) * H0 := by
      dsimp only [d', H0]; ring
    have hc11 : (gh : ℤ) * (d2 : ℤ) * h1 * q11 = (h : ℤ) * quadFormQ a1 b1 := by
      calc (gh : ℤ) * (d2 : ℤ) * h1 * q11
          = ((gh : ℤ) * h1) * ((d2 : ℤ) * q11) := by ring
        _ = (h : ℤ) * quadFormQ a1 b1 := by rw [hh_eq, hq11]
    have hc12 : (gh : ℤ) * (d2 : ℤ) * h1 * (q12 * k) =
        (h : ℤ) * (quadBilinQ a1 b1 a2 b2 * k) := by
      calc (gh : ℤ) * (d2 : ℤ) * h1 * (q12 * k)
          = ((gh : ℤ) * h1) * ((d2 : ℤ) * q12) * k := by ring
        _ = (h : ℤ) * (quadBilinQ a1 b1 a2 b2 * k) := by rw [hh_eq, hq12]; ring
    have hc22 : (gh : ℤ) * (d2 : ℤ) * h1 * (q22 * k ^ 2) =
        (h : ℤ) * (quadFormQ a2 b2 * k ^ 2) := by
      calc (gh : ℤ) * (d2 : ℤ) * h1 * (q22 * k ^ 2)
          = ((gh : ℤ) * h1) * ((d2 : ℤ) * q22) * k ^ 2 := by ring
        _ = (h : ℤ) * (quadFormQ a2 b2 * k ^ 2) := by rw [hh_eq, hq22]; ring
    have hU_exp : Polynomial.C ((gh : ℤ) * (d2 : ℤ)) * U =
        Polynomial.C ((h : ℤ) * H0) * (x + y) -
          Polynomial.C (h : ℤ) *
            (Polynomial.C (quadFormQ a1 b1) * Polynomial.X ^ 2 +
              Polynomial.C (quadBilinQ a1 b1 a2 b2 * k) * Polynomial.X +
              Polynomial.C (quadFormQ a2 b2 * k ^ 2)) := by
      dsimp only [U]
      calc Polynomial.C ((gh : ℤ) * (d2 : ℤ)) *
            (Polynomial.C (d' * (h : ℤ)) * (x + y) -
              Polynomial.C h1 *
                (Polynomial.C q11 * Polynomial.X ^ 2 +
                  Polynomial.C (q12 * k) * Polynomial.X +
                  Polynomial.C (q22 * k ^ 2)))
          = Polynomial.C ((gh : ℤ) * (d2 : ℤ) * (d' * (h : ℤ))) * (x + y) -
              (Polynomial.C ((gh : ℤ) * (d2 : ℤ) * h1 * q11) * Polynomial.X ^ 2 +
                Polynomial.C ((gh : ℤ) * (d2 : ℤ) * h1 * (q12 * k)) * Polynomial.X +
                Polynomial.C ((gh : ℤ) * (d2 : ℤ) * h1 * (q22 * k ^ 2))) := by
            simp only [map_mul]
            ring
        _ = Polynomial.C ((h : ℤ) * H0) * (x + y) -
              Polynomial.C (h : ℤ) *
                (Polynomial.C (quadFormQ a1 b1) * Polynomial.X ^ 2 +
                  Polynomial.C (quadBilinQ a1 b1 a2 b2 * k) * Polynomial.X +
                  Polynomial.C (quadFormQ a2 b2 * k ^ 2)) := by
            rw [hcoeff1, hc11, hc12, hc22]
            simp only [map_mul]
            ring
    rw [hU_exp, hQ_poly]
    dsimp only [z]
    rw [map_mul]
    ring
  have hF_eq : Polynomial.C (((gh : ℤ) * (d2 : ℤ)) ^ 2) *
      m1ZeroQuartic d2 h gh a1 b1 a2 b2 k = Polynomial.C ((h : ℤ) ^ 2) * P := by
    change Polynomial.C (((gh : ℤ) * (d2 : ℤ)) ^ 2) *
      (Polynomial.C (4 * (h : ℤ) ^ 3) * x * y * z - U ^ 2) =
      Polynomial.C ((h : ℤ) ^ 2) * P
    have h4 : ((gh : ℤ) * (d2 : ℤ)) ^ 2 * (4 * (h : ℤ) ^ 3) = (h : ℤ) ^ 2 * (4 * H0) := by
      dsimp only [H0]; ring
    calc Polynomial.C (((gh : ℤ) * (d2 : ℤ)) ^ 2) *
          (Polynomial.C (4 * (h : ℤ) ^ 3) * x * y * z - U ^ 2)
        = Polynomial.C (((gh : ℤ) * (d2 : ℤ)) ^ 2 * (4 * (h : ℤ) ^ 3)) * x * y * z -
            (Polynomial.C ((gh : ℤ) * (d2 : ℤ)) * U) ^ 2 := by
          simp only [map_pow, map_mul]
          ring
      _ = Polynomial.C ((h : ℤ) ^ 2 * (4 * H0)) * x * y * z -
            (Polynomial.C (h : ℤ) * (x * y + x * z + y * z)) ^ 2 := by
          rw [h4, hU]
      _ = Polynomial.C ((h : ℤ) ^ 2) * P := by
          dsimp only [P]
          simp only [map_pow, map_mul]
          ring
  have hdisc := congrArg quarticDisc hF_eq
  rw [quarticDisc_C_mul, quarticDisc_C_mul] at hdisc
  have hP_disc := quarticDisc_P_int a1 b1 a2 b2 H0 k
  dsimp only at hP_disc
  rw [hdet] at hP_disc
  change (((gh : ℤ) * (d2 : ℤ)) ^ 2) ^ 6 *
      quarticDisc (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k) =
    ((h : ℤ) ^ 2) ^ 6 * quarticDisc P at hdisc
  rw [hP_disc] at hdisc
  have hscale_ne : (((gh : ℤ) * (d2 : ℤ)) ^ 2) ^ 6 ≠ 0 := by
    have hgh_ne : (gh : ℤ) ≠ 0 := by omega
    have hd2_ne : (d2 : ℤ) ≠ 0 := by omega
    exact pow_ne_zero 6 (pow_ne_zero 2 (mul_ne_zero hgh_ne hd2_ne))
  apply mul_left_cancel₀ hscale_ne
  rw [hdisc]
  dsimp only [H0]
  have hh8 : (h : ℤ) ^ 8 = (gh : ℤ) ^ 8 * h1 ^ 8 := by
    rw [← hh_eq, mul_pow]
  have hrhs :
      (((gh : ℤ) * (d2 : ℤ)) ^ 2) ^ 6 *
        (256 * (d2 : ℤ) ^ 2 * (h : ℤ) ^ 6 * h1 ^ 8 * k ^ 3 *
          (a1 * (d2 : ℤ) * (gh : ℤ) ^ 2 * (h : ℤ) - k) ^ 3 *
          (b1 * (d2 : ℤ) * (gh : ℤ) ^ 2 * (h : ℤ) + k) ^ 3 *
          ((a1 - b1) ^ 3 * (d2 : ℤ) * (gh : ℤ) ^ 2 * (h : ℤ) -
            9 * quadFormQ a1 b1 * k)) =
      256 * (d2 : ℤ) ^ 14 * (gh : ℤ) ^ 4 * (h : ℤ) ^ 6 * ((gh : ℤ) ^ 8 * h1 ^ 8) * k ^ 3 *
        (a1 * (d2 : ℤ) * (gh : ℤ) ^ 2 * (h : ℤ) - k) ^ 3 *
        (b1 * (d2 : ℤ) * (gh : ℤ) ^ 2 * (h : ℤ) + k) ^ 3 *
        ((a1 - b1) ^ 3 * (d2 : ℤ) * (gh : ℤ) ^ 2 * (h : ℤ) -
          9 * quadFormQ a1 b1 * k) := by
    ring
  change _ = (((gh : ℤ) * (d2 : ℤ)) ^ 2) ^ 6 *
    (256 * (d2 : ℤ) ^ 2 * (h : ℤ) ^ 6 * h1 ^ 8 * k ^ 3 *
      (a1 * (d2 : ℤ) * (gh : ℤ) ^ 2 * (h : ℤ) - k) ^ 3 *
      (b1 * (d2 : ℤ) * (gh : ℤ) ^ 2 * (h : ℤ) + k) ^ 3 *
      ((a1 - b1) ^ 3 * (d2 : ℤ) * (gh : ℤ) ^ 2 * (h : ℤ) -
        9 * quadFormQ a1 b1 * k))
  rw [hrhs, ← hh8]
  ring

private lemma quadFormQ_pos_of_det
    (d2 : ℕ) (a1 b1 a2 b2 : ℤ) (hd2 : 1 ≤ d2)
    (hdet : a1 * b2 - a2 * b1 = (d2 : ℤ)) :
    0 < quadFormQ a1 b1 := by
  have h4 : 4 * quadFormQ a1 b1 = (2 * a1 + b1) ^ 2 + 3 * b1 ^ 2 := by
    dsimp only [quadFormQ]; ring
  have hnonneg : 0 ≤ quadFormQ a1 b1 := by nlinarith
  have hne : quadFormQ a1 b1 ≠ 0 := by
    intro h0
    have hb1 : b1 = 0 := by nlinarith
    have ha1 : a1 = 0 := by nlinarith
    subst ha1; subst hb1
    omega
  omega

private lemma m1ZeroQuartic_disc_zero_encard_le_four
    (d2 h gh : ℕ) (a1 b1 a2 b2 : ℤ)
    (hd2 : 1 ≤ d2) (hh : 1 ≤ h) (hgh : 1 ≤ gh) (hgh_dvd : gh ∣ h)
    (hdet : a1 * b2 - a2 * b1 = (d2 : ℤ))
    (hdvd1 : (d2 : ℤ) ∣ quadFormQ a1 b1)
    (hdvd12 : (d2 : ℤ) ∣ quadBilinQ a1 b1 a2 b2)
    (hdvd2 : (d2 : ℤ) ∣ quadFormQ a2 b2) :
    Set.encard {k : ℤ | quarticDisc (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k) = 0} ≤ 4 := by
  let M : ℤ := (d2 : ℤ) * (gh : ℤ) ^ 2 * (h : ℤ)
  let cQ : ℤ := 9 * quadFormQ a1 b1
  have hQpos : 0 < quadFormQ a1 b1 := quadFormQ_pos_of_det d2 a1 b1 a2 b2 hd2 hdet
  have hcQ_ne : cQ ≠ 0 := by dsimp only [cQ]; omega
  have hh1_pos : 1 ≤ h / gh := Nat.div_pos (Nat.le_of_dvd hh hgh_dvd) hgh
  have hpre_ne : 256 * (d2 : ℤ) ^ 2 * (h : ℤ) ^ 6 * ((h / gh : ℕ) : ℤ) ^ 8 ≠ 0 := by
    positivity
  let S : Finset ℤ := {0, a1 * M, -(b1 * M), ((a1 - b1) ^ 3 * M) / cQ}
  have hsub : {k : ℤ | quarticDisc (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k) = 0} ⊆ (S : Set ℤ) := by
    intro k hk
    change quarticDisc (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k) = 0 at hk
    rw [m1ZeroQuartic_exact_disc d2 h gh a1 b1 a2 b2 k hd2 hgh hgh_dvd hdet
      hdvd1 hdvd12 hdvd2] at hk
    have hk' : (256 * (d2 : ℤ) ^ 2 * (h : ℤ) ^ 6 * ((h / gh : ℕ) : ℤ) ^ 8) *
        k ^ 3 * (a1 * M - k) ^ 3 * (b1 * M + k) ^ 3 *
        ((a1 - b1) ^ 3 * M - cQ * k) = 0 := by
      dsimp only [M, cQ]
      rw [← hk]
      ring
    simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton]
    rcases mul_eq_zero.mp hk' with h1234 | h5
    · rcases mul_eq_zero.mp h1234 with h123 | h4
      · rcases mul_eq_zero.mp h123 with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact absurd h1 hpre_ne
          · left
            by_contra h0
            exact pow_ne_zero 3 h0 h2
        · right; left
          have h3' : a1 * M - k = 0 := by
            by_contra h0
            exact pow_ne_zero 3 h0 h3
          linarith
      · right; right; left
        have h4' : b1 * M + k = 0 := by
          by_contra h0
          exact pow_ne_zero 3 h0 h4
        linarith
    · right; right; right
      have heq : (a1 - b1) ^ 3 * M = cQ * k := by linarith
      rw [heq, Int.mul_ediv_cancel_left k hcQ_ne]
  calc Set.encard {k : ℤ | quarticDisc (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k) = 0}
      ≤ Set.encard (S : Set ℤ) := Set.encard_le_encard hsub
    _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
    _ ≤ 4 := by
        exact_mod_cast (show S.card ≤ 4 by
          dsimp only [S]
          have h1 := Finset.card_insert_le (0 : ℤ)
            {a1 * M, -(b1 * M), ((a1 - b1) ^ 3 * M) / cQ}
          have h2 := Finset.card_insert_le (a1 * M)
            {-(b1 * M), ((a1 - b1) ^ 3 * M) / cQ}
          have h3 := Finset.card_insert_le (-(b1 * M))
            {((a1 - b1) ^ 3 * M) / cQ}
          have h4 := Finset.card_singleton (((a1 - b1) ^ 3 * M) / cQ)
          omega)

private lemma rpow_pow_eq {B : ℝ} (hB : 0 ≤ B) (r : ℝ) (n : ℕ) :
    (B ^ r) ^ n = B ^ (r * (n : ℝ)) := by
  rw [← Real.rpow_natCast (B ^ r) n, ← Real.rpow_mul hB]

private lemma abs_k_upper_bound
    (B : ℝ) (d2 h gh : ℕ) (a2 b2 k : ℤ)
    (hBpos : 0 < B) (hd2_pos : 0 < (d2 : ℝ))
    (hgh_le : (gh : ℝ) ≤ B ^ ((1 : ℝ) / 100))
    (hd'_le : (h : ℝ) * (gh : ℝ) * (d2 : ℝ) ≤ 2 * B ^ ((101 : ℝ) / 100))
    (hd2_half_le : (d2 : ℝ) ^ ((1 : ℝ) / 2) ≤ Real.sqrt 2 * B ^ ((101 : ℝ) / 200))
    (he2_ge : Real.sqrt ((2 : ℝ) / 3) * (d2 : ℝ) ^ ((1 : ℝ) / 2) ≤
      Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2))
    (hk_lt : |(k : ℝ)| <
      2 * ((h * gh ^ 2 * d2 ^ 2 : ℕ) : ℝ) / Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2)) :
    |(k : ℝ)| ≤ 8 * B ^ ((305 : ℝ) / 200) := by
  have hsqrt23_pos : (0 : ℝ) < Real.sqrt ((2 : ℝ) / 3) := Real.sqrt_pos.mpr (by norm_num)
  have hd2_half_pos : (0 : ℝ) < (d2 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hd2_pos _
  have he2_pos : (0 : ℝ) < Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) :=
    lt_of_lt_of_le (mul_pos hsqrt23_pos hd2_half_pos) he2_ge
  have hk_mul : |(k : ℝ)| * Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) ≤
      2 * ((h * gh ^ 2 * d2 ^ 2 : ℕ) : ℝ) := ((lt_div_iff₀ he2_pos).mp hk_lt).le
  have h1 : |(k : ℝ)| * (Real.sqrt ((2 : ℝ) / 3) * (d2 : ℝ) ^ ((1 : ℝ) / 2)) ≤
      2 * ((h : ℝ) * (gh : ℝ) ^ 2 * (d2 : ℝ) ^ 2) := by
    calc |(k : ℝ)| * (Real.sqrt ((2 : ℝ) / 3) * (d2 : ℝ) ^ ((1 : ℝ) / 2))
        ≤ |(k : ℝ)| * Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left he2_ge (abs_nonneg _)
      _ ≤ 2 * ((h * gh ^ 2 * d2 ^ 2 : ℕ) : ℝ) := hk_mul
      _ = 2 * ((h : ℝ) * (gh : ℝ) ^ 2 * (d2 : ℝ) ^ 2) := by push_cast; ring
  have hd2_sq_split : (d2 : ℝ) ^ 2 =
      (d2 : ℝ) * (d2 : ℝ) ^ ((1 : ℝ) / 2) * (d2 : ℝ) ^ ((1 : ℝ) / 2) := by
    have hh_sq : (d2 : ℝ) ^ ((1 : ℝ) / 2) * (d2 : ℝ) ^ ((1 : ℝ) / 2) = (d2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hd2_pos.le]
    calc (d2 : ℝ) ^ 2 = (d2 : ℝ) * (d2 : ℝ) := by ring
      _ = (d2 : ℝ) * ((d2 : ℝ) ^ ((1 : ℝ) / 2) * (d2 : ℝ) ^ ((1 : ℝ) / 2)) := by rw [hh_sq]
      _ = (d2 : ℝ) * (d2 : ℝ) ^ ((1 : ℝ) / 2) * (d2 : ℝ) ^ ((1 : ℝ) / 2) := by ring
  have h2 : |(k : ℝ)| * Real.sqrt ((2 : ℝ) / 3) ≤
      2 * (gh : ℝ) * ((h : ℝ) * (gh : ℝ) * (d2 : ℝ)) * (d2 : ℝ) ^ ((1 : ℝ) / 2) := by
    apply le_of_mul_le_mul_right _ hd2_half_pos
    calc |(k : ℝ)| * Real.sqrt ((2 : ℝ) / 3) * (d2 : ℝ) ^ ((1 : ℝ) / 2)
        = |(k : ℝ)| * (Real.sqrt ((2 : ℝ) / 3) * (d2 : ℝ) ^ ((1 : ℝ) / 2)) := by ring
      _ ≤ 2 * ((h : ℝ) * (gh : ℝ) ^ 2 * (d2 : ℝ) ^ 2) := h1
      _ = 2 * (gh : ℝ) * ((h : ℝ) * (gh : ℝ) * (d2 : ℝ)) *
            (d2 : ℝ) ^ ((1 : ℝ) / 2) * (d2 : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [hd2_sq_split]; ring
  have h3 : 2 * (gh : ℝ) * ((h : ℝ) * (gh : ℝ) * (d2 : ℝ)) * (d2 : ℝ) ^ ((1 : ℝ) / 2) ≤
      4 * Real.sqrt 2 * B ^ ((305 : ℝ) / 200) := by
    calc 2 * (gh : ℝ) * ((h : ℝ) * (gh : ℝ) * (d2 : ℝ)) * (d2 : ℝ) ^ ((1 : ℝ) / 2)
        ≤ 2 * B ^ ((1 : ℝ) / 100) * (2 * B ^ ((101 : ℝ) / 100)) *
            (Real.sqrt 2 * B ^ ((101 : ℝ) / 200)) := by gcongr
      _ = 4 * Real.sqrt 2 *
            (B ^ ((1 : ℝ) / 100) * B ^ ((101 : ℝ) / 100) * B ^ ((101 : ℝ) / 200)) := by ring
      _ = 4 * Real.sqrt 2 * B ^ ((305 : ℝ) / 200) := by
          rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
          norm_num
  have hconst : 4 * Real.sqrt 2 ≤ 8 * Real.sqrt ((2 : ℝ) / 3) := by
    have hsq : (4 * Real.sqrt 2) ^ 2 ≤ (8 * Real.sqrt ((2 : ℝ) / 3)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg ((2 : ℝ) / 3)]
  apply le_of_mul_le_mul_right _ hsqrt23_pos
  calc |(k : ℝ)| * Real.sqrt ((2 : ℝ) / 3)
      ≤ 4 * Real.sqrt 2 * B ^ ((305 : ℝ) / 200) := h2.trans h3
    _ ≤ (8 * Real.sqrt ((2 : ℝ) / 3)) * B ^ ((305 : ℝ) / 200) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = 8 * B ^ ((305 : ℝ) / 200) * Real.sqrt ((2 : ℝ) / 3) := by ring

private lemma m1ZeroQuartic_disc_upper_bound
    (B : ℝ) (d2 h gh : ℕ) (a1 b1 a2 b2 k : ℤ)
    (hd2 : 1 ≤ d2) (hh : 1 ≤ h) (hgh : 1 ≤ gh) (hgh_dvd : gh ∣ h)
    (hdet : a1 * b2 - a2 * b1 = (d2 : ℤ))
    (hdvd1 : (d2 : ℤ) ∣ quadFormQ a1 b1)
    (hdvd12 : (d2 : ℤ) ∣ quadBilinQ a1 b1 a2 b2)
    (hdvd2 : (d2 : ℤ) ∣ quadFormQ a2 b2)
    (hB : (10 : ℝ) ^ 10 ≤ B)
    (hd'_lt : ((h * gh * d2 : ℕ) : ℝ) < 2 * B ^ ((101 : ℝ) / 100))
    (hh_le : (h : ℝ) ≤ B ^ ((1 : ℝ) / 100))
    (he1_ge : Real.sqrt ((2 : ℝ) / 3) * (d2 : ℝ) ^ ((1 : ℝ) / 2) ≤
      Real.sqrt ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2))
    (he1_le_e2 : Real.sqrt ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) ≤
      Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2))
    (he2_le : Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) ≤
      Real.sqrt 2 * (d2 : ℝ) ^ ((1 : ℝ) / 2))
    (hk_lt : |(k : ℝ)| <
      2 * ((h * gh ^ 2 * d2 ^ 2 : ℕ) : ℝ) / Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2)) :
    |((quarticDisc (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k) : ℤ) : ℝ)| ≤
      (1024 * 512 * 1728 * 1728 * 992 : ℝ) * B ^ 19 := by
  have hB1 : (1 : ℝ) ≤ B := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 10 by norm_num]
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have hBpos : (0 : ℝ) < B := by linarith
  have hd2_pos : (0 : ℝ) < (d2 : ℝ) := by exact_mod_cast hd2
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hgh_ge1 : (1 : ℝ) ≤ (gh : ℝ) := by exact_mod_cast hgh
  have hgh_le : (gh : ℝ) ≤ B ^ ((1 : ℝ) / 100) := by
    have : (gh : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.le_of_dvd hh hgh_dvd
    linarith
  have hh1_le : ((h / gh : ℕ) : ℝ) ≤ B ^ ((1 : ℝ) / 100) := by
    have : ((h / gh : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.div_le_self h gh
    linarith
  have hd'_eq : ((h * gh * d2 : ℕ) : ℝ) = (h : ℝ) * (gh : ℝ) * (d2 : ℝ) := by push_cast; ring
  have hd'_le : (h : ℝ) * (gh : ℝ) * (d2 : ℝ) ≤ 2 * B ^ ((101 : ℝ) / 100) := by
    rw [← hd'_eq]; exact hd'_lt.le
  have hd2_le : (d2 : ℝ) ≤ 2 * B ^ ((101 : ℝ) / 100) := by
    have hhg : (1 : ℝ) ≤ (h : ℝ) * (gh : ℝ) := by nlinarith
    have h1 : (d2 : ℝ) ≤ (h : ℝ) * (gh : ℝ) * (d2 : ℝ) := by nlinarith
    linarith
  have hd2_half_le : (d2 : ℝ) ^ ((1 : ℝ) / 2) ≤ Real.sqrt 2 * B ^ ((101 : ℝ) / 200) := by
    calc (d2 : ℝ) ^ ((1 : ℝ) / 2)
        ≤ (2 * B ^ ((101 : ℝ) / 100)) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow hd2_pos.le hd2_le (by norm_num)
      _ = 2 ^ ((1 : ℝ) / 2) * (B ^ ((101 : ℝ) / 100)) ^ ((1 : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = Real.sqrt 2 * B ^ ((101 : ℝ) / 200) := by
          rw [← Real.sqrt_eq_rpow, ← Real.rpow_mul hB0]
          norm_num
  have he1_le : Real.sqrt ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) ≤ 2 * B ^ ((101 : ℝ) / 200) := by
    calc Real.sqrt ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2)
        ≤ Real.sqrt 2 * (d2 : ℝ) ^ ((1 : ℝ) / 2) := he1_le_e2.trans he2_le
      _ ≤ Real.sqrt 2 * (Real.sqrt 2 * B ^ ((101 : ℝ) / 200)) :=
          mul_le_mul_of_nonneg_left hd2_half_le (Real.sqrt_nonneg 2)
      _ = (Real.sqrt 2 * Real.sqrt 2) * B ^ ((101 : ℝ) / 200) := by ring
      _ = 2 * B ^ ((101 : ℝ) / 200) := by rw [Real.mul_self_sqrt (by norm_num)]
  have ha1_le : |(a1 : ℝ)| ≤ 2 * B ^ ((101 : ℝ) / 200) := by
    calc |(a1 : ℝ)| = Real.sqrt ((a1 : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (b1 : ℝ)])
      _ ≤ 2 * B ^ ((101 : ℝ) / 200) := he1_le
  have hb1_le : |(b1 : ℝ)| ≤ 2 * B ^ ((101 : ℝ) / 200) := by
    calc |(b1 : ℝ)| = Real.sqrt ((b1 : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a1 : ℝ)])
      _ ≤ 2 * B ^ ((101 : ℝ) / 200) := he1_le
  have hk_le : |(k : ℝ)| ≤ 8 * B ^ ((305 : ℝ) / 200) :=
    abs_k_upper_bound B d2 h gh a2 b2 k hBpos hd2_pos hgh_le hd'_le hd2_half_le
      (he1_ge.trans he1_le_e2) hk_lt
  let M : ℝ := (d2 : ℝ) * (gh : ℝ) ^ 2 * (h : ℝ)
  have hM_nonneg : 0 ≤ M := by positivity
  have hM_le : M ≤ 2 * B ^ ((102 : ℝ) / 100) := by
    calc M = (gh : ℝ) * ((h : ℝ) * (gh : ℝ) * (d2 : ℝ)) := by dsimp only [M]; ring
      _ ≤ B ^ ((1 : ℝ) / 100) * (2 * B ^ ((101 : ℝ) / 100)) := by gcongr
      _ = 2 * (B ^ ((1 : ℝ) / 100) * B ^ ((101 : ℝ) / 100)) := by ring
      _ = 2 * B ^ ((102 : ℝ) / 100) := by rw [← Real.rpow_add hBpos]; norm_num
  have hf1 : |(a1 : ℝ) * M - (k : ℝ)| ≤ 12 * B ^ ((305 : ℝ) / 200) := by
    calc |(a1 : ℝ) * M - (k : ℝ)|
        ≤ |(a1 : ℝ) * M| + |(k : ℝ)| := abs_sub _ _
      _ = |(a1 : ℝ)| * M + |(k : ℝ)| := by rw [abs_mul, abs_of_nonneg hM_nonneg]
      _ ≤ (2 * B ^ ((101 : ℝ) / 200)) * (2 * B ^ ((102 : ℝ) / 100)) +
            8 * B ^ ((305 : ℝ) / 200) := by gcongr
      _ = 4 * (B ^ ((101 : ℝ) / 200) * B ^ ((102 : ℝ) / 100)) +
            8 * B ^ ((305 : ℝ) / 200) := by ring
      _ = 12 * B ^ ((305 : ℝ) / 200) := by
          rw [← Real.rpow_add hBpos]
          norm_num
          ring
  have hf2 : |(b1 : ℝ) * M + (k : ℝ)| ≤ 12 * B ^ ((305 : ℝ) / 200) := by
    calc |(b1 : ℝ) * M + (k : ℝ)|
        ≤ |(b1 : ℝ) * M| + |(k : ℝ)| := abs_add_le _ _
      _ = |(b1 : ℝ)| * M + |(k : ℝ)| := by rw [abs_mul, abs_of_nonneg hM_nonneg]
      _ ≤ (2 * B ^ ((101 : ℝ) / 200)) * (2 * B ^ ((102 : ℝ) / 100)) +
            8 * B ^ ((305 : ℝ) / 200) := by gcongr
      _ = 4 * (B ^ ((101 : ℝ) / 200) * B ^ ((102 : ℝ) / 100)) +
            8 * B ^ ((305 : ℝ) / 200) := by ring
      _ = 12 * B ^ ((305 : ℝ) / 200) := by
          rw [← Real.rpow_add hBpos]
          norm_num
          ring
  have hab_le : |(a1 : ℝ) - (b1 : ℝ)| ≤ 4 * B ^ ((101 : ℝ) / 200) := by
    calc |(a1 : ℝ) - (b1 : ℝ)|
        ≤ |(a1 : ℝ)| + |(b1 : ℝ)| := abs_sub _ _
      _ ≤ 2 * B ^ ((101 : ℝ) / 200) + 2 * B ^ ((101 : ℝ) / 200) := by gcongr
      _ = 4 * B ^ ((101 : ℝ) / 200) := by ring
  have hQ_le : |(quadFormQ a1 b1 : ℝ)| ≤ 12 * B ^ ((101 : ℝ) / 100) := by
    have hq_cast : (quadFormQ a1 b1 : ℝ) =
        (a1 : ℝ) ^ 2 + (a1 : ℝ) * (b1 : ℝ) + (b1 : ℝ) ^ 2 := by
      dsimp only [quadFormQ]; push_cast; ring
    rw [hq_cast]
    calc |(a1 : ℝ) ^ 2 + (a1 : ℝ) * (b1 : ℝ) + (b1 : ℝ) ^ 2|
        ≤ |(a1 : ℝ) ^ 2 + (a1 : ℝ) * (b1 : ℝ)| + |(b1 : ℝ) ^ 2| := abs_add_le _ _
      _ ≤ |(a1 : ℝ) ^ 2| + |(a1 : ℝ) * (b1 : ℝ)| + |(b1 : ℝ) ^ 2| := by
          gcongr; exact abs_add_le _ _
      _ = |(a1 : ℝ)| ^ 2 + |(a1 : ℝ)| * |(b1 : ℝ)| + |(b1 : ℝ)| ^ 2 := by
          rw [abs_pow, abs_mul, abs_pow]
      _ ≤ (2 * B ^ ((101 : ℝ) / 200)) ^ 2 +
            (2 * B ^ ((101 : ℝ) / 200)) * (2 * B ^ ((101 : ℝ) / 200)) +
            (2 * B ^ ((101 : ℝ) / 200)) ^ 2 := by gcongr
      _ = 12 * (B ^ ((101 : ℝ) / 200) * B ^ ((101 : ℝ) / 200)) := by ring
      _ = 12 * B ^ ((101 : ℝ) / 100) := by rw [← Real.rpow_add hBpos]; norm_num
  have hf3 : |((a1 : ℝ) - (b1 : ℝ)) ^ 3 * M - 9 * (quadFormQ a1 b1 : ℝ) * (k : ℝ)| ≤
      992 * B ^ ((507 : ℝ) / 200) := by
    have ht1 : |((a1 : ℝ) - (b1 : ℝ)) ^ 3 * M| ≤ 128 * B ^ ((507 : ℝ) / 200) := by
      calc |((a1 : ℝ) - (b1 : ℝ)) ^ 3 * M|
          = |(a1 : ℝ) - (b1 : ℝ)| ^ 3 * M := by rw [abs_mul, abs_pow, abs_of_nonneg hM_nonneg]
        _ ≤ (4 * B ^ ((101 : ℝ) / 200)) ^ 3 * (2 * B ^ ((102 : ℝ) / 100)) := by gcongr
        _ = 128 * ((B ^ ((101 : ℝ) / 200)) ^ 3 * B ^ ((102 : ℝ) / 100)) := by ring
        _ = 128 * B ^ ((507 : ℝ) / 200) := by
            rw [rpow_pow_eq hB0 ((101 : ℝ) / 200) 3, ← Real.rpow_add hBpos]
            norm_num
    have ht2 : |9 * (quadFormQ a1 b1 : ℝ) * (k : ℝ)| ≤ 864 * B ^ ((507 : ℝ) / 200) := by
      calc |9 * (quadFormQ a1 b1 : ℝ) * (k : ℝ)|
          = 9 * |(quadFormQ a1 b1 : ℝ)| * |(k : ℝ)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9)]
        _ ≤ 9 * (12 * B ^ ((101 : ℝ) / 100)) * (8 * B ^ ((305 : ℝ) / 200)) := by gcongr
        _ = 864 * (B ^ ((101 : ℝ) / 100) * B ^ ((305 : ℝ) / 200)) := by ring
        _ = 864 * B ^ ((507 : ℝ) / 200) := by rw [← Real.rpow_add hBpos]; norm_num
    calc |((a1 : ℝ) - (b1 : ℝ)) ^ 3 * M - 9 * (quadFormQ a1 b1 : ℝ) * (k : ℝ)|
        ≤ |((a1 : ℝ) - (b1 : ℝ)) ^ 3 * M| + |9 * (quadFormQ a1 b1 : ℝ) * (k : ℝ)| := abs_sub _ _
      _ ≤ 128 * B ^ ((507 : ℝ) / 200) + 864 * B ^ ((507 : ℝ) / 200) := add_le_add ht1 ht2
      _ = 992 * B ^ ((507 : ℝ) / 200) := by ring
  have hpre : 256 * (d2 : ℝ) ^ 2 * (h : ℝ) ^ 6 * ((h / gh : ℕ) : ℝ) ^ 8 ≤
      1024 * B ^ ((216 : ℝ) / 100) := by
    calc 256 * (d2 : ℝ) ^ 2 * (h : ℝ) ^ 6 * ((h / gh : ℕ) : ℝ) ^ 8
        ≤ 256 * (2 * B ^ ((101 : ℝ) / 100)) ^ 2 *
            (B ^ ((1 : ℝ) / 100)) ^ 6 * (B ^ ((1 : ℝ) / 100)) ^ 8 := by gcongr
      _ = 1024 * ((B ^ ((101 : ℝ) / 100)) ^ 2 *
            (B ^ ((1 : ℝ) / 100)) ^ 6 * (B ^ ((1 : ℝ) / 100)) ^ 8) := by ring
      _ = 1024 * B ^ ((216 : ℝ) / 100) := by
          rw [rpow_pow_eq hB0 ((101 : ℝ) / 100) 2,
            rpow_pow_eq hB0 ((1 : ℝ) / 100) 6,
            rpow_pow_eq hB0 ((1 : ℝ) / 100) 8,
            ← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
          norm_num
  have hk3 : |(k : ℝ)| ^ 3 ≤ 512 * B ^ ((915 : ℝ) / 200) := by
    calc |(k : ℝ)| ^ 3 ≤ (8 * B ^ ((305 : ℝ) / 200)) ^ 3 := by gcongr
      _ = 512 * (B ^ ((305 : ℝ) / 200)) ^ 3 := by ring
      _ = 512 * B ^ ((915 : ℝ) / 200) := by
          rw [rpow_pow_eq hB0 ((305 : ℝ) / 200) 3]; norm_num
  have hf1_3 : |(a1 : ℝ) * M - (k : ℝ)| ^ 3 ≤ 1728 * B ^ ((915 : ℝ) / 200) := by
    calc |(a1 : ℝ) * M - (k : ℝ)| ^ 3 ≤ (12 * B ^ ((305 : ℝ) / 200)) ^ 3 := by gcongr
      _ = 1728 * (B ^ ((305 : ℝ) / 200)) ^ 3 := by ring
      _ = 1728 * B ^ ((915 : ℝ) / 200) := by
          rw [rpow_pow_eq hB0 ((305 : ℝ) / 200) 3]; norm_num
  have hf2_3 : |(b1 : ℝ) * M + (k : ℝ)| ^ 3 ≤ 1728 * B ^ ((915 : ℝ) / 200) := by
    calc |(b1 : ℝ) * M + (k : ℝ)| ^ 3 ≤ (12 * B ^ ((305 : ℝ) / 200)) ^ 3 := by gcongr
      _ = 1728 * (B ^ ((305 : ℝ) / 200)) ^ 3 := by ring
      _ = 1728 * B ^ ((915 : ℝ) / 200) := by
          rw [rpow_pow_eq hB0 ((305 : ℝ) / 200) 3]; norm_num
  rw [m1ZeroQuartic_exact_disc d2 h gh a1 b1 a2 b2 k hd2 hgh hgh_dvd hdet
    hdvd1 hdvd12 hdvd2]
  have hcast :
      ((256 * (d2 : ℤ) ^ 2 * (h : ℤ) ^ 6 * ((h / gh : ℕ) : ℤ) ^ 8 * k ^ 3 *
        (a1 * (d2 : ℤ) * (gh : ℤ) ^ 2 * (h : ℤ) - k) ^ 3 *
        (b1 * (d2 : ℤ) * (gh : ℤ) ^ 2 * (h : ℤ) + k) ^ 3 *
        ((a1 - b1) ^ 3 * (d2 : ℤ) * (gh : ℤ) ^ 2 * (h : ℤ) -
          9 * quadFormQ a1 b1 * k) : ℤ) : ℝ) =
      (256 * (d2 : ℝ) ^ 2 * (h : ℝ) ^ 6 * ((h / gh : ℕ) : ℝ) ^ 8) *
        (k : ℝ) ^ 3 * ((a1 : ℝ) * M - (k : ℝ)) ^ 3 * ((b1 : ℝ) * M + (k : ℝ)) ^ 3 *
        (((a1 : ℝ) - (b1 : ℝ)) ^ 3 * M - 9 * (quadFormQ a1 b1 : ℝ) * (k : ℝ)) := by
    dsimp only [M]
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_natCast,
      Int.cast_ofNat, mul_assoc]
  rw [hcast, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 256 * (d2 : ℝ) ^ 2 * (h : ℝ) ^ 6 *
      ((h / gh : ℕ) : ℝ) ^ 8)]
  calc (256 * (d2 : ℝ) ^ 2 * (h : ℝ) ^ 6 * ((h / gh : ℕ) : ℝ) ^ 8) *
        |(k : ℝ)| ^ 3 * |(a1 : ℝ) * M - (k : ℝ)| ^ 3 * |(b1 : ℝ) * M + (k : ℝ)| ^ 3 *
        |((a1 : ℝ) - (b1 : ℝ)) ^ 3 * M - 9 * (quadFormQ a1 b1 : ℝ) * (k : ℝ)|
      ≤ (1024 * B ^ ((216 : ℝ) / 100)) *
          (512 * B ^ ((915 : ℝ) / 200)) *
          (1728 * B ^ ((915 : ℝ) / 200)) *
          (1728 * B ^ ((915 : ℝ) / 200)) *
          (992 * B ^ ((507 : ℝ) / 200)) := by gcongr
    _ = (1024 * 512 * 1728 * 1728 * 992 : ℝ) *
          (B ^ ((216 : ℝ) / 100) * B ^ ((915 : ℝ) / 200) * B ^ ((915 : ℝ) / 200) *
            B ^ ((915 : ℝ) / 200) * B ^ ((507 : ℝ) / 200)) := by ring
    _ = (1024 * 512 * 1728 * 1728 * 992 : ℝ) * B ^ ((3684 : ℝ) / 200) := by
          rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos, ← Real.rpow_add hBpos,
            ← Real.rpow_add hBpos]
          norm_num
    _ ≤ (1024 * 512 * 1728 * 1728 * 992 : ℝ) * B ^ (19 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num : ((3684 : ℝ) / 200) ≤ (19 : ℝ)))
            (by norm_num)
    _ = (1024 * 512 * 1728 * 1728 * 992 : ℝ) * B ^ 19 := by
          rw [show (19 : ℝ) = ((19 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem m1_zero_Fk_disc_exact :
    (∀ (d2 h gh : ℕ) (a1 b1 a2 b2 : ℤ),
      1 ≤ d2 → 1 ≤ h → 1 ≤ gh → gh ∣ h →
      a1 * b2 - a2 * b1 = (d2 : ℤ) →
      (d2 : ℤ) ∣ quadFormQ a1 b1 →
      (d2 : ℤ) ∣ quadBilinQ a1 b1 a2 b2 →
      (d2 : ℤ) ∣ quadFormQ a2 b2 →
      ((∀ k : ℤ,
        quarticDisc (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k) =
          256 * (d2 : ℤ) ^ 2 * (h : ℤ) ^ 6 * ((h / gh : ℕ) : ℤ) ^ 8 * k ^ 3 *
            (a1 * (d2 : ℤ) * (gh : ℤ) ^ 2 * (h : ℤ) - k) ^ 3 *
            (b1 * (d2 : ℤ) * (gh : ℤ) ^ 2 * (h : ℤ) + k) ^ 3 *
            ((a1 - b1) ^ 3 * (d2 : ℤ) * (gh : ℤ) ^ 2 * (h : ℤ) -
              9 * quadFormQ a1 b1 * k)) ∧
        Set.encard {k : ℤ | quarticDisc (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k) = 0} ≤ 4)) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (B : ℝ) (d2 h gh : ℕ) (a1 b1 a2 b2 k : ℤ),
        1 ≤ d2 → 1 ≤ h → 1 ≤ gh → gh ∣ h →
        a1 * b2 - a2 * b1 = (d2 : ℤ) →
        (d2 : ℤ) ∣ quadFormQ a1 b1 →
        (d2 : ℤ) ∣ quadBilinQ a1 b1 a2 b2 →
        (d2 : ℤ) ∣ quadFormQ a2 b2 →
        (10 : ℝ) ^ 10 ≤ B →
        B ^ ((98 : ℝ) / 100) < ((h * gh * d2 : ℕ) : ℝ) →
        ((h * gh * d2 : ℕ) : ℝ) < 2 * B ^ ((101 : ℝ) / 100) →
        (h : ℝ) ≤ B ^ ((1 : ℝ) / 100) →
        Real.sqrt ((2 : ℝ) / 3) * (d2 : ℝ) ^ ((1 : ℝ) / 2) ≤
          Real.sqrt ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) →
        Real.sqrt ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) ≤
          Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) →
        Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) ≤
          Real.sqrt 2 * (d2 : ℝ) ^ ((1 : ℝ) / 2) →
        |(k : ℝ)| <
          2 * ((h * gh ^ 2 * d2 ^ 2 : ℕ) : ℝ) / Real.sqrt ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) →
        |((quarticDisc (m1ZeroQuartic d2 h gh a1 b1 a2 b2 k) : ℤ) : ℝ)| ≤ C * B ^ 19) := by
  refine ⟨?_, ?_⟩
  · intro d2 h gh a1 b1 a2 b2 hd2 hh hgh hgh_dvd hdet hdvd1 hdvd12 hdvd2
    exact ⟨fun k => m1ZeroQuartic_exact_disc d2 h gh a1 b1 a2 b2 k hd2 hgh hgh_dvd
      hdet hdvd1 hdvd12 hdvd2,
      m1ZeroQuartic_disc_zero_encard_le_four d2 h gh a1 b1 a2 b2 hd2 hh hgh hgh_dvd
        hdet hdvd1 hdvd12 hdvd2⟩
  · refine ⟨1024 * 512 * 1728 * 1728 * 992, by norm_num, ?_⟩
    intro B d2 h gh a1 b1 a2 b2 k hd2 hh hgh hgh_dvd hdet hdvd1 hdvd12 hdvd2
      hB _ hd'_lt hh_le he1_ge he1_le_e2 he2_le hk_lt
    exact m1ZeroQuartic_disc_upper_bound B d2 h gh a1 b1 a2 b2 k hd2 hh hgh hgh_dvd
      hdet hdvd1 hdvd12 hdvd2 hB hd'_lt hh_le he1_ge he1_le_e2 he2_le hk_lt

end Cl3SecondMoment
end
